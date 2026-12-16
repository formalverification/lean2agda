/-
File: scripts/lyphyser/Closure.lean

The dependency closure of some declarations, counted the same way at two
Lean pins: this project's (v4.33.1) and lyphyser/lean2agda's
(v4.12.0-rc1), for the differential comparison of issue M2-10
(docs/related-work.md, "lyphyser/lean2agda: the comparison").  Each tool
reads a declaration as its own pin elaborated it, so a ratio of output
sizes or Agda times is read against what each had to translate; this
script says how much that was.

The closure follows `dependencyClosure` in
`translator/Lean2Agda/Core/Closure.lean`: the constants of a
declaration's type and value (a projection's structure, `Nat` for a
numeral, and a string literal's kernel expansion), an inductive's block,
constructors and recursors, a constructor's inductive, a recursor's
block, constructors and rule right-hand sides, a definition's mutual
block, and the quotient package.  It uses only API present at both pins,
so the same file runs under both:

    lean --run scripts/lyphyser/Closure.lean MODULE... : DECL...

with `LEAN_PATH` set (by `lake env`) when a module is not in core; the
separator is a colon because `lean --run` takes `--` for itself.  It
prints the closure's size, its counts by kind, and its axioms.  With no
declaration after the colon, the roots are every constant the named
modules own, as `selectRoots` chooses them, less the old code
generator's auxiliary constants (`_rarg`, `_closed_N`, `_spec_N` and the
like), which v4.12.0-rc1 keeps in the environment and v4.33.1 does not.
With `roots` as the first argument it prints those roots instead, one a
line; run.sh passes the list to the tool, so that both tools start from
the same declarations.  (Given no declaration, the tool itself translates
every constant of the environment whose name is not internal.)
-/
import Lean

open Lean

/-- The string literal's kernel expansion names these constants: the
`String` constructor over `List Char` up to v4.2x, `String.ofList` once
`String` holds a byte array; whichever the environment has. -/
def stringConstants (env : Environment) : Array Name :=
  let base := #[`String, `List.cons, `List.nil, `Char, `Char.ofNat, `Nat]
  if env.contains `String.ofList then base.push `String.ofList else base.push `String.mk

def exprConstants (env : Environment) (e : Expr) : Array Name := Id.run do
  let mut names : NameSet := {}
  let mut todo : List Expr := [e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .const n _ => names := names.insert n
    | .proj n _ b => names := names.insert n; todo := b :: todo
    | .lit (.natVal _) => names := names.insert `Nat
    | .lit (.strVal _) => names := (stringConstants env).foldl (·.insert ·) names
    | .app f a => todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .mdata _ b => todo := b :: todo
    | _ => pure ()
  return names.toList.toArray

def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def recursorIndex (env : Environment) : NameMap (Array Name) :=
  env.constants.fold (init := {}) fun index _ info =>
    match info with
    | .recInfo r => r.all.foldl (fun index n =>
        index.insert n (((index.find? n).getD #[]).push r.name)) index
    | _ => index

def directDependencies (env : Environment) (recursors : NameMap (Array Name))
    (info : ConstantInfo) : Array Name := Id.run do
  let mut deps := exprConstants env info.type
  if let some value := valueOf info then
    deps := deps ++ exprConstants env value
  deps := deps ++ match info with
    | .inductInfo v => v.all.toArray ++ v.ctors.toArray ++ ((recursors.find? v.name).getD #[])
    | .ctorInfo v => #[v.induct]
    | .recInfo v => v.rules.foldl (fun ns r =>
        ns ++ #[r.ctor] ++ exprConstants env r.rhs) v.all.toArray
    | .defnInfo v => v.all.toArray
    | .thmInfo v => v.all.toArray
    | .opaqueInfo v => v.all.toArray
    | .quotInfo _ => #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind]
    | _ => #[]
  return deps

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- A constant of the old code generator: a name with a component that
it appends (`Nat.fold._rarg`, `instHAdd._rarg`,
`List.foldl._at.Lean.MacroScopesView.review._spec_1`).  Their types name
the compiler's `_obj` and `_neutral`, which are not constants.  An
`_override` (`Lean.Name.hash._override`) is not one of them: both pins
keep those, as unsafe definitions. -/
def isCompilerAuxiliary (name : Name) : Bool :=
  name.components.any fun c => match c with
    | .str _ s => s == "_rarg" || s == "_boxed" || s == "_at"
        || s.startsWith "_closed_" || s.startsWith "_lambda_" || s.startsWith "_elambda_"
        || s.startsWith "_spec_" || s.startsWith "_cstage"
    | _ => false

def moduleRoots (env : Environment) (modules : Array Name) : Array Name :=
  env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some i =>
      if modules.contains env.header.moduleNames[i.toNat]! && !isCompilerAuxiliary name
      then names.push name else names
    | none => names

/-- The closure, and the names it reaches that the environment lacks.  At
v4.12.0-rc1 a few compiler declarations name `_obj` and `_neutral`, the
compiler's pseudo-types, which are not constants; the translator's own
closure at v4.33.1 refuses a missing name, and none is missing there. -/
def closure (env : Environment) (roots : Array Name) : Array Name × Array Name := Id.run do
  let recursors := recursorIndex env
  let mut queue := roots
  let mut missing : Array Name := #[]
  let mut seen : NameSet := roots.foldl (·.insert ·) {}
  let mut next := 0
  while next < queue.size do
    let name := queue[next]!
    next := next + 1
    let some info := env.find? name
      | do missing := missing.push name; continue
    for dep in directDependencies env recursors info do
      unless seen.contains dep do
        seen := seen.insert dep
        queue := queue.push dep
  return (queue.filter (env.contains ·), missing)

def main (args : List String) : IO UInt32 := do
  let (printRoots, args) := match args with
    | "roots" :: rest => (true, rest)
    | _ => (false, args)
  let (mods, decls) := match args.span (· != ":") with
    | (mods, _ :: decls) => (mods, decls)
    | (mods, []) => (mods, [])
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  let named := decls.toArray.map fun d => (Syntax.decodeNameLit ("`" ++ d)).getD d.toName
  let roots := if named.isEmpty then moduleRoots env (mods.toArray.map String.toName) else named
  if printRoots then
    for n in roots.qsort (toString · < toString ·) do
      IO.println n
    return 0
  let (names, missing) := closure env roots
  do
    IO.println s!"lean {Lean.versionString}"
    IO.println s!"roots {roots.size}"
    IO.println s!"closure {names.size}"
    let kinds := names.foldl (init := ({} : Std.HashMap String Nat)) fun m n =>
      match env.find? n with
      | some info => m.insert (kind info) ((m.getD (kind info) 0) + 1)
      | none => m
    for k in ["axiom", "definition", "theorem", "opaque", "quot", "inductive", "constructor", "recursor"] do
      IO.println s!"{k} {kinds.getD k 0}"
    let axioms := names.filter fun n => match env.find? n with
      | some (.axiomInfo _) => true
      | _ => false
    IO.println s!"axioms {(axioms.qsort (toString · < toString ·)).toList}"
    IO.println s!"missing {(missing.qsort (toString · < toString ·)).toList}"
    return 0
