<!-- File: docs/translator/printing.md -->

# Printing expressions

The printer turns a Lean kernel expression into Agda text under profile U
(`--type-in-type --rewriting`, postulates allowed), and the sharing pass
first moves repeated closed subterms into auxiliary definitions, so that
the text stays near the size of the shared term.  Issue [#17] implements
both, in `translator/Lean2Agda/Core/Print.lean` and `Core/Share.lean`, and
a scaffold, `Core/Scaffold.lean`, that tests them with Agda; [#18] added
the inductive types ([`inductives.md`][inductives]), [#20] gave the
scaffold its rules for definitions, theorems, opaque constants and
axioms, and the fallback that unfolds a theorem when a dependent needs
it, [#21] gave the quotient primitives the kernel's computation rules as
rewrite rules, and [#19] defined the recursors by pattern matching
([`inductives.md`][inductives-recursors], Recursors).  The measurements
behind the choices below are in the dated reports
[`printing-blowup`][report], [`opaque-theorems`][report-opaque] and
[`quotient-rules`][report-quot].

## Command line

`--out DIR` now also writes the scaffold as a tree of Agda modules
([#22], [`modules.md`][modules]): one module per Lean module of the
closure, each at the path of its names sidecar ([`naming.md`][naming]),
with the library file `U.agda-lib`, a `libraries` file naming it, the
module `U.Everything` importing every module, and `refusals.txt`, one line
per declaration the scaffold refuses (below).  For example, the following
writes `out/U/Init/Prelude.agda`, `out/U/Init/Core.agda` and the others
beside their sidecars, then checks them module by module in dependency
order, listing the refusals of each:

```sh
cd translator
lake exe lean2agda --out out Init.Data.Nat.Gcd -- Nat.gcd_self
python3 ../scripts/python/agda_check.py --refusals --messages --listings listed out
```

`--split BYTES` sets the size past which a module is cut into parts,
1,000,000 bytes of printed Agda by default; `--split 0` never cuts.

`--arithmetic agda`, the default, emits the operation table of [#31] for
the operations Lean's kernel accelerates on `Nat`, and `--arithmetic
lean` emits Lean's compiled definitions of them as any other, the control
of the table's measurements ([`nat-operations.md`][nat-operations]).

`--share N` sets the sharing threshold, 32 by default; `--share 0` turns
off the sharing of subterms, and leaves the table of string literals
(The sharing pass, below).  The listing, `closure.txt` and standard
output are as before.  The sidecars are those of the shared closure, so
that they map the auxiliary definitions' identifiers back to their
structured names too.
`agda_check.py --refusals --without-rewrite` checks the tree with its
`REWRITE` pragmas removed (Quotients, below), as `scaffold_check.py
--without-rewrite` does for one module.

## The printer

The printer works in two pure stages.  `printExpr` turns an `Expr` into a
small Agda syntax tree, `AgdaTerm`, deciding names, visibilities and
projections; `AgdaTerm.render` lays the tree out by a precedence table.
The entry points are `Printer.type`, `Printer.clause` and
`Printer.telescope`, named in the hand-off below.

### Applications and visibility

A kernel application `f a₁ … aₙ` does not record whether each argument is
explicit, implicit or an instance, and Agda needs to know, so the printer
reads it from the type of the head.  When that type is not syntactically a
Pi type (an instance of `DecidableEq α` applied to two arguments), the
kernel's own `whnf` exposes one; when the head is neither a constant nor a
bound variable, the kernel's `check` infers its type.  Both are pure
functions of the environment (`Lean.Kernel.whnf`, `Lean.Kernel.check`).
To give them closed terms, the printer replaces each bound variable by a
free variable of its own, entered in a local context with its binder's
type.  An instance argument is always passed, in instance braces
`⦃ a ⦄`; Agda never searches for one.

### Binders

Lean's binder information maps to Agda's visibility as follows:

| Lean | Agda binder | Agda argument |
| --- | --- | --- |
| `default` | `(x : A)` | `a` |
| `implicit` | `{x : A}` | `{a}` |
| `strictImplicit` | `{x : A}` | `{a}` |
| `instImplicit` | `⦃ x : A ⦄` | `⦃ a ⦄` |

Agda has no strict implicit binders; an implicit one is the nearest.  A
Pi type whose body does not use its binder prints without a name:
`A → B`, `{_ : A} → B`, or `⦃ _ : A ⦄ → B`.  A lambda always carries its
binder's type, `λ (x : A) → b`, so that Agda can infer it as the head of
a beta redex.

A binder's name is a readable base followed by the subscript decimal of
its depth, the number of binders around it: `n₀`, `inst₁`, `α₂`.  The base
is the last string component of the Lean name with its macro scopes
erased, keeping ASCII letters, digits and Greek letters other than `λ`;
kernel binder names are often hygienic
(`x._@.Init.Data.List.Basic.1090560813._hygCtx._hyg.13`), and the base is
`x` whenever nothing readable is left.  The rule has three consequences,
as follows:

+  Binders in scope at once have different depths, so their names differ.
+  Every binder name contains a subscript digit, and every constant
   identifier is ASCII ([`naming.md`][naming]), so a binder never shadows a
   constant.
+  No Agda keyword ends in a subscript digit, so `data₂` is a name.  A
   sort name does (`Set₁`, `Setω₂`), so the bases `Set`, `Prop`, `SSet`,
   `Setω`, `Propω` and `SSetω` become `x`.

Lean's own binders test the first and third.  `ByteArray`'s field is
named `data`, and without the subscripts Agda stops on a parse error; in
`nat-gcd-self`'s closure, binders that share a base then shadow each
other, and the type of `HEq.rec` no longer checks.

### Binder repair

Lean accepts a lambda whose binder information differs from the Pi type it
is checked against; Agda refuses one whose visibility differs.  The printer
prints every lambda that Agda checks against a known type with that type's
visibility, exposing the Pi type by `whnf` when needed.  A lambda is
checked against a known type at the top of a definition's value (against
its declared type), as an argument (against the parameter's type), as a
`let` value, and as the body of another such lambda.  A projection function
is the common top-level case: `And.left : {a b : Prop} → a ∧ b → a` has the
value `fun a b self => self.1`.

A definition prints as a clause whose left-hand side takes the value's
leading lambdas as patterns, `And:left {a₀} {b₁} self₂ = …`, because Agda
inserts a definition's leading implicit patterns itself and would then
refuse an implicit lambda on the right.  The counts are in the report: in
every type and value of `nat-gcd-self`'s closure, 29 repairs at the top and
198 below it, which is what the scaffold now prints; when it printed the
types and the root's value only, it made 16, all below the top.  With the
repair turned off, Agda refuses four of that scaffold's types with
`WrongHidingInLambda`, one of which otherwise checks, and both repaired
definitions of the printing fixture.

Lean also compares a term that is not a lambda up to binder information:
`Nat.le.brecOn` passes `@Nat.le.below n motive`, of type
`{a : Nat} → n.le a → Prop`, as the motive of `Nat.le.rec`, whose type
asks for `(a : Nat) → n.le a → Prop`.  Agda refuses that with
`Nat !=< Nat:le n₀ _`, so the printer eta-expands such an argument: when
the expected type is syntactically a Pi type and the argument is an
application of a constant or a variable whose own type has a Pi binder of
another visibility in the same leading positions, it prints
`λ (a₂ : Nat) → λ (x₃ : Nat:le n₀ a₂) → Nat:le:below {n₀} {motive₁} {a₂} x₃`,
the binders the expected type's (an eta repair, counted apart from the
lambda repairs).  The type of an argument headed by anything else would
need the kernel's `check`, which the printer does not spend on it.  On
the code before the repair, every golden whose closure holds
`Nat.le.brecOn` refused it, and `Nat.le_of_ble_eq_true` with the same
`Nat !=< …`, recursors defined or not; with the repair both check.  The
printing fixture's `etaRepaired` is the test.

The same expansion applies when the expected type's leading run of
hidden binders holds an instance binder, visibilities equal or not.
Checking a term against such a type, Agda inserts the hidden binders and
then searches for each instance the term takes, and it can find two: the
binder, and an instance already in scope, such as a record's instance
field in a class's `recOn` (`LawfulBEq.recOn`, refused on `main` with
`UnsolvedConstraints`) or, in a recursor's clause, the pattern variable
for a constructor's instance field (`Std.DTreeMap.Internal.Impl.WF.rec`,
whose minor premise `alter₈` has a type that begins
`{x₃ : α₀ → Set} → ⦃ inst₄ : LawfulEqOrd α₀ ⦄ → …`).  The expansion
passes the binders themselves, typed:
`λ {x₃ : α₀ → Set} → λ ⦃ inst₄ : LawfulEqOrd α₀ ⦄ → … →
alter₈ {x₃} ⦃ inst₄ ⦄ …`.  The
printing fixture's `instanceRepaired` and `hiddenInstanceRepaired`, and
the recursor fixture's `Holder`, are the tests.

### The precedence table

A binding form (`λ`, a Pi type, an arrow, `let`) extends as far right as
it can, so it binds loosest; application binds tighter and associates to
the left; atoms (names, `Set`, literals) bind tightest.  Each position asks
for a minimum, and a term below it is parenthesized, as follows:

| Position | Accepts without parentheses |
| --- | --- |
| an application's head | an application or an atom |
| an explicit argument | an atom |
| an implicit or instance argument, inside its braces | anything |
| an arrow's domain | an application or an atom |
| a binder's type, inside its delimiters | anything |
| the right of an arrow, a `λ` body, a `let` body | anything |

One lexical rule overrides the table: `{{` is Agda's ASCII instance brace,
so an implicit argument that is itself an implicit Pi type, the one term
that renders starting with `{`, is spaced inside its braces,
`f { {x : A} → B }`.  `real-sqrt-nonneg`'s scaffold had such an argument
and failed to parse until the rule was added.  `tests/Printing.lean`
checks the table on 28 cases.

### Sorts under profile U

Every sort prints as `Set`, `Prop` and `imax u v` included, and the
scaffold's one option about sorts is `--type-in-type` (its other,
`--rewriting`, is for the quotient's computation rules, below).  lyphyser's
output adds `--prop` and prints `Prop` for `Sort 0`
([`related-work.md`][related]),
but Agda's `Prop` and `Set` are different sorts, and a Lean constant whose
universe parameter is instantiated at zero then receives a `Prop` where its
printed type has `Set`.  Measured on the scaffolds of `nat-gcd-succ` and
`nat-gcd-self`, printing `Prop` for every sort whose level normalizes to
zero, under `--prop --type-in-type`, raises Agda's refusals from 6 to 17
and from 7 to 20, every new one `UnequalSorts Prop != Set`.  The cost of
`Set` everywhere is definitional proof irrelevance, which Agda's `Set`
lacks; the encoding of `Prop` is [#27]'s question, and specializing
constants by which universe parameters are zero is [#28]'s.

That specialization exists since [#28], behind `--specialize`, off by
default ([`levels.md`][levels]): each constant is emitted as its
instances, one per pattern of its split level parameters at zero, and a
reference `c.{us}` prints as the instance its levels select (`Eq#n`,
`Eq#z`).  Sorts still print as `Set`, so a specialized scaffold checks as
its constants did.  The printing of `Prop` is the second switch, `--prop`,
a measurement: a sort whose level is zero prints as `Prop`, under
`--prop --type-in-type --rewriting`.  Measured again on 2026-11-24, on the
scaffolds as they are now: without the specialization `--prop` leaves 253
of `nat-gcd-self`'s 329 declarations and 203 of `nat-gcd-succ`'s 261, with
65 and 43 refusals `UnequalSorts`; with it every declaration of both
checks, and `UnequalSorts` does not occur.

### Literals

A natural number literal prints as a decimal, of any size; the scaffold
binds Lean's `Nat` to `BUILTIN NATURAL`.  A string literal is a kernel
term of its own, which Lean's kernel expands on demand to
`String.ofList` over `List.cons.{0} Char (Char.ofNat k)` for each code
point `k`, ending in `List.nil.{0} Char` (`string_lit_to_constructor`,
[`nat-operations.md`][nat-operations-strings]).  Since [#88] the
scaffold has no string literal of its own: `String` and `Char` are the
records Lean declares, and a literal prints as that expansion,

    String:ofList (List:cons {Char} (Char:ofNat 97) (List:cons {Char} (Char:ofNat 98) (List:nil {Char})))

for `"ab"`, with one `Char.ofNat` per code point whatever its UTF-8
length (`λ` is `Char:ofNat 955`, `𝔸` is `Char:ofNat 120120`) and
`String:ofList (List:nil {Char})` for `""`.  The scaffold prints the
expansion once per distinct literal, in the literal's definition, and a
reference to that definition wherever the literal occurs (the table of
literals, under The sharing pass, below); the printer prints a literal
it meets directly, in a recursor's rule or a constructor's type read
from the environment, as the expansion in place.  None of the three
corpus entries has a string literal; the printing fixture's `greeting`
and the fixture `TranslatorTests.Input.Strings` do.

### Projections

`Expr.proj S i t` from a type `S` that the scaffold declares as a record
prints as Agda's projection of the field, `S.fᵢ {params} t`, its
parameters passed implicitly, or as instance arguments for those `S`
declares as instances, as Agda's projections take them
([`inductives.md`][inductives-projections]); `String` is such a record
since [#88].  From a type with one constructor that is not a record (a
type whose constructor binds a parameter explicitly) it prints through
the type's recursor, as every projection did before [#18]:
`S.rec {params} {λ self → Tᵢ} (λ f₀ … fₙ₋₁ → fᵢ) t`, where `Tᵢ` is the
field's type with each earlier field replaced by its projection from
`self`, as the kernel types a projection.  For a field
whose type mentions an earlier field, that checks because the recursor
computes on the constructor ([#19]); the recursor fixture's
`RecursorFixtures.Tagged.value`, a dependent field of a type whose
constructor binds its parameter, is the test.  The printing fixture's
dependent field `PrintFixtures.Dependent.value`, which Agda refused
printed through the recursor, checks as a field projection.

### Other constructors

+  `letE` prints as `let x : A; x = v in b`; Agda's `let` substitutes, so it
   gives Agda's checker no sharing ([gap catalog][catalog-let]).
+  `mdata` is dropped.  lean4export strips it too, but the environment's
   values carry it.
+  `const` prints as `agdaIdent` inside the module that owns the constant,
   and with the owner's module path before it elsewhere
   (`Naming.qualified`, [`modules.md`][modules]).
+  A loose bound variable, a free variable and a metavariable are refused
   with a reason; none occurs in a compiled constant.

## The sharing pass

The pass looks at each declaration's type and value as a graph of distinct
subterms, identified by structural equality that keeps binder names and
binder information (`ExprStructEq`).  It counts how often each subterm
would occur in the printed tree, from the roots down, and shares a subterm
when all of the following hold:

+  it is closed (`hasLooseBVars` is false, a constant-time test);
+  it occurs twice or more in the printed tree, counting a shared subterm's
   contents once, since it is printed once;
+  it has at least the threshold's number of expression nodes, 32 by
   default;
+  it is not a lambda, since a lambda takes its visibility from where it
   occurs and a reference to a definition would lose it.

A shared subterm becomes an auxiliary definition named
`owner._share.k` (`owner:~ushare:~nk` in Agda), numbered in order inside its
owner, so that its name never depends on other declarations.  Its source
module is its owner's, its level parameters are the owner's that occur in
it, and its type is the kernel's, inferred from the subterm as it occurred.
The pass rewrites every occurrence to a reference, orders the closure again
by strongly connected groups so that each auxiliary precedes its users,
and `addAuxiliaries` adds the auxiliaries to the environment through the
kernel, which checks each one.

On the corpus entries the pass changes little, and the report says why:
their terms are not much shared.  Printing every type and value of
`nat-gcd-self`'s closure gives 431,486 bytes without the pass and 417,558
with it, against an export of 684,821 bytes and 10,818 expression records;
the printed tree has 4.4 nodes per distinct subterm overall and 23.5 in the
worst declaration without the pass.  The threshold trades repetition
against auxiliaries, each of which repeats its long name and adds a type:
at 32 the bytes are lowest for `nat-gcd-succ` and 2.2% above the lowest
for `nat-gcd-self`, with 9 and 15 auxiliaries where a threshold of 8 makes
133 and 218.  What Agda refuses does not change with the threshold, and
its checking time stays under a second.  On a term that is shared, the
pass is what keeps the text linear: the fixture `PrintFixtures.doubling`,
`Nat.add` doubled ten times, prints in 19,498 bytes without the pass and
1,288 with it, and the doubling of 2^20 leaves in `tests/Printing.lean`
prints 2^22 − 3 nodes without it and 100 with it.  The pass shares closed
subterms only, within one declaration; open repetition and sharing across
declarations are [#44]'s, but for string literals, below.

**The table of literals** ([#88]).  Before it shares any subterm, the
pass gives each distinct string literal of the closure one auxiliary
definition, its kernel expansion of type `String` (`tabulateLiterals`),
and replaces every occurrence of the literal in a declaration's type or
value by a reference to it, in every declaration of the closure, so
that a literal prints once however many declarations hold it:
`Init.Core`'s closure holds 742 literals, 85 distinct, in 62
declarations, its macro and unexpander rules' syntax kinds above all.
The definitions are as follows:

+  named `String._lit` followed by the literal's text as one more name
   component, `String:~ulit:ab` in Agda for `"ab"`, `String:~ulit:~e`
   for `""` and `String:~ulit:a~x22~b~x5c~c~xa~` for `"a\"b\\c\n"`,
   since Agda's identifier escapes a component injectively
   ([`naming.md`][naming]): the name is the literal's alone, never the
   closure's, and no two literals share one;
+  owned by `String.ofList`'s module, `Init.Prelude`, which every module
   holding a literal imports, since it declares `String`; every other
   module names a definition by that module's path, and the sidecar of
   `Init.Prelude` maps each back to its Lean name;
+  added to the environment through the kernel, which checks each, before
   any subterm is shared, so that a shared subterm may mention one;
+  free of cycles: their values name `String.ofList`, `List.cons`,
   `List.nil`, `Char` and `Char.ofNat`, whose closure of 373 constants
   holds no literal, so that no definition refers back to itself and
   `breakCycles` postulates none of what they unfold to.

A recursor's computation rules are left as they are, as the sharing pass
leaves them, and the printer expands a literal there in place.  On
`Init.Core`'s closure the table costs 85 definitions of 31,908 bytes, and
printing each literal in place instead, the expansion before the sharing
pass so that a literal repeated within one declaration is shared, makes
the tree 11% larger and Agda 18% slower
([`nat-operations.md`][nat-operations-strings] has the numbers).

## The scaffold

The scaffold declares a closure's constants under
`{-# OPTIONS --type-in-type --rewriting #-}`, one Agda module per Lean
module ([`modules.md`][modules]); `--rewriting` is in every module's
pragma, since Agda refuses a module that imports one using it without it.
Issues [#18], [#20] and [#21] settled how each kind of declaration is
emitted, as follows:

+  the inductive types, each block of them one declaration: a record for
   each type with one constructor and no indices, a data type for each
   other, `Nat` among them, bound to `BUILTIN NATURAL`
   ([`inductives.md`][inductives]);
+  the recursive cores of the operations Lean's kernel accelerates on
   `Nat` (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.beq`,
   `Nat.ble`, `Nat.div.go`, `Nat.modCore.go`, `Nat.bitwise`,
   `Nat.shiftLeft`, `Nat.shiftRight`), under the comment `-- operation
   table`, as Agda's builtins or as Lean's clauses over them, with the
   helpers they use, each before its first user in its home module, a
   rewrite rule for `Nat.sub`'s equation at a successor, with two that
   make the rules confluent, just before `Nat.sub`, which refers to them
   so that its users import the rules,
   and `Bool` bound to `BUILTIN BOOL` ([#31],
   [`nat-operations.md`][nat-operations]); Lean's wrappers around the
   cores (`Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`) are definitions as
   any other;
+  a definition (`defnInfo`) is a transparent definition, its signature
   and its printed clause, since Lean's terms rely on unfolding it; the
   projection functions of records, whose values print as the records'
   field projections, `partial` definitions' `_unsafe_rec` companions and
   the sharing pass's auxiliary definitions are definitions too, the
   table's definitions of the closure's string literals among them;
+  a theorem (`thmInfo`) is a definition inside an `opaque` block of its
   own, under the comment `-- theorem`, so that Agda's conversion checking
   never unfolds a proof: Lean's kernel compares proofs by proof
   irrelevance before it unfolds anything ([gap catalog][catalog-irrel]),
   and under profile U, where every sort is `Set`, nothing stops Agda from
   unfolding a proof term while comparing two of them except the block;
+  one of Lean's opaque constants (`opaqueInfo`, which a `partial def`
   also makes, with an inhabitant of its type as the value) is a
   definition inside an `opaque` block, under `-- opaque constant`: the
   value Lean's kernel never unfolds, kept but never unfolded;
+  the recursors of each block of inductive types are one definition by
   pattern matching, under the comment `-- recursor`, whose clauses are
   the kernel's computation rules ([`inductives.md`][inductives-recursors]),
   `String`'s among them since [#88];
+  an axiom is a postulate, and so are the quotient primitives,
   `Quot.lift` and `Quot.ind` each followed by its computation rule as a
   rewrite rule (Quotients, below).

Three refinements, as follows:

+  **Instances** are definitions like any other, with no `instance`
   keyword on the Agda side.  The printer passes every instance argument
   explicitly, in instance braces, so Agda never searches for one; an
   `instance` declaration would add a second resolution, Agda's, that
   could pick a different instance from the one Lean's elaborator
   recorded; and Agda never considers an instance whose type has explicit
   arguments, warning `InstanceWithExplicitArg` (a probe on 2026-10-13),
   which many of Lean's have once their classes unfold
   (`instDecidableEqNat : DecidableEq Nat` is `(a b : Nat) → Decidable
   (a = b)`).
+  **Cycles**.  A definition whose printed value refers to itself, or to a
   definition that refers back to it, is postulated under the comment
   `-- cyclic definition, postulated`.  Lean's kernel accepts such a cycle
   only among the `_unsafe_rec` companions of `partial` definitions, whose
   safety is `partial` (`lean-findings.md`, LF-3), and Agda could check
   none of them.
+  **Refusals**.  `sorryAx`, every `unsafe` declaration, and whatever
   depends on one of those are left out of the module, and `refusals.txt`
   names each with its kind and the reason: `sorryAx: a proof left to
   sorry`, `unsafe: exempt from Lean's kernel`, or `depends on X, and
   through it on Y` naming the direct dependency and the root.  Each
   module's header counts those of its own Lean module.  An `unsafe` inductive type is refused
   with its constructors and recursor before `Inductive.lean` sees it, so
   the `NO_POSITIVITY_CHECK` block of [`inductives.md`][inductives]
   reaches a module only through a caller that declares one itself; the
   sharing pass leaves an `unsafe` declaration unshared, since the kernel
   would refuse a safe auxiliary definition made from a subterm of its
   value.  Nothing in the eight committed exports is refused.
   `Init.Prelude`'s closure (2,314 constants) refuses 22: `sorryAx`,
   eleven unsafe definitions, two unsafe opaque constants and the eight
   unsafe compiler axioms, with no dependents, since nothing safe rests on
   them (`lean-findings.md`, LF-2 and LF-3); its 32 `_unsafe_rec`
   companions are postulated as cycles.  The fixture
   `tests/TranslatorTests/Input/Kinds.lean` has one of each kind, and the
   inductive types' fixture has the unsafe type `Bad`.

Inside a module, declarations follow the closure's groups, and inside a
group (an inductive type with its recursor) the printed references decide.
A module sits at the path of its source module's sidecar, so a reverse
lookup of an identifier needs only the sidecar beside the module, or, for
a part of a split module, beside the module it is a part of.

### Quotients

Lean's kernel reduces `Quot.lift f h (Quot.mk r a)` to `f a` and
`Quot.ind mk (Quot.mk r a)` to `mk a` ([gap catalog][catalog-quot]).  A
postulated `Quot.lift` does not compute, so before [#21] Agda refused
`funext`, whose proof relies on the first rule, at
`Quot:lift (λ f₈ → f₈ x₇) (λ x₈ x₉ h₁₀ → h₁₀ x₇) (Quot:mk eqv₅ f₂)`.  The
scaffold keeps `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` and the axiom
`Quot.sound` as postulates and states the two rules as Agda rewrite rules,
as follows:

+  every scaffold's options include `--rewriting`, and the block of `Eq`
   declares it the rewrite relation with `{-# BUILTIN REWRITE Eq #-}`, as
   `Nat`'s carries `BUILTIN NATURAL`;
+  after the postulate of `Quot.lift` comes a postulate `Quot:lift-β` of
   `Quot.lift f h (Quot.mk r a) = f a`, under the comment
   `-- computation rule` and followed by `{-# REWRITE Quot:lift-β #-}`, and
   after the postulate of `Quot.ind`, likewise, `Quot:ind-β` of
   `Quot.ind mk (Quot.mk r a) = mk a`; a closure without `Quot` has
   neither;
+  each rule's type is the statement of Lean's `Quot.liftBeta` or
   `Quot.indBeta`, which `tests/Scaffold.lean` checks in the kernel, built
   in `Scaffold.lean` rather than read from the environment, since
   `init_quot` is in `Init.Prelude` and the two theorems are in
   `Init.Core`; the printer prints it, so that its left-hand side applies
   `Quot:lift` and `Quot:mk` with the visibilities every printed
   application of them has,
   `Quot:lift {α₀} {r₁} {β₂} f₃ h₄ (Quot:mk {α₀} r₁ a₅)`;
+  the rules' identifiers end in `-β`, two characters no `agdaIdent`
   produces (it escapes both), so they cannot collide with a Lean
   constant's; they name no Lean constant, so no names sidecar has them.

A probe, run on 2026-10-13 and again on 2026-11-08, settled the two
questions the emission rests on, under Agda 2.8.0, as follows:

+  Agda accepts the emitted `Eq`, a data type with an implicit parameter
   and two indices, as the rewrite relation: the manual asks only that the
   relation take at least two arguments, the last two visible;
+  Agda accepts a rule whose left-hand side applies a postulate,
   `Quot:lift` or `Quot:ind`, to another, `Quot:mk`, and gives no
   `RewriteVariablesBoundInSingleton` warning.

With both rules the golden's `funext` checks, and without them it fails
with the golden's refusal, word for word; a lift into a function type
applied to one more argument, and a lift under a binder whose result is a
function only by eta (the shape of `funext`'s proof), fire as well.
`--safe` refuses `--rewriting` (`[SafeFlagPragma] The --safe mode does not
allow OPTIONS pragma --rewriting`), with `--confluence-check` too, so no
safe profile can state the rules; there the parameter record's
propositional rule and the normalizer's casts take their place ([#30]).

`agda_check.py --refusals --without-rewrite` checks a tree with its
`REWRITE` pragmas removed (`scaffold_check.py --without-rewrite` one
module), the rules left as postulates that never fire: a
declaration that checks with the pragmas and is refused without them is
one a rule fired for, and so one that needs a cast in the safe profiles.
The harness checks the fixture `tests/TranslatorTests/Input/Quotients.lean`
both ways; [`quotient-rules`][report-quot] gives the record for the corpus
scaffolds and `Init.Core`, beside the declarations whose check reduces
`Quot.lift` or `Quot.ind` in Lean's kernel.

### What Agda checks, and the fallback

Agda parsed and scope-checked every single-module scaffold, which is the
first acceptance criterion of [#17] ("prints and re-parses"), for the
three core-Lean corpus entries in `make test-translator` and for all
twelve entries of `corpus/manifest.json` in `make scaffold-corpus` (the
report gives the table).  Agda's time grew faster than the module: 6 s for
0.7 MB, 187 s for 3.0 MB, and 28 minutes for `real-sqrt-nonneg`'s 7.5 MB,
which is one reason for [#22]'s one module per Lean module.  In a tree,
Agda scope-checks a module only once the modules it imports type-check
(`--only-scope-checking` applies to the module named, not to its imports),
so the parse and scope check now happen inside the type-checking loop
below, whose first run of each module reports any such error.
Scope-checking does not see visibility or precedence errors, which still
parse, so the scaffold is type-checked in any case.  Not every declaration
can check: until the emitters of [#26], [#27] and [#31] exist, Agda lacks
some of the reductions and conversions that Lean's kernel used.
`scripts/python/scaffold_check.py` type-checks a scaffold module anyway,
running Agda on a scratch copy until the rest checks, and
`scripts/python/agda_check.py --refusals` runs it on each module of a tree
in dependency order ([`modules.md`][modules]).  At each error it does one
of three things, as follows:

+  when the error's message, before the lines saying what Agda was
   checking, names a theorem that is still in its `opaque` block, the
   theorem is re-emitted as a transparent definition, under the comment
   `-- theorem, unfolded for D` naming the declaration that needed it,
   and the listing records `unfolded T for D`: this is [#20]'s fallback,
   driven by Agda's own complaint rather than by hand;
+  otherwise, when Agda refuses a declaration's clause, or its
   termination checker refuses a recursor block, the declaration becomes
   a postulate of its type, or one postulate per member of the block, so
   that what uses it still checks (`refused value`);
+  when Agda refuses a declaration's type, the declaration and everything
   that refers to it are dropped (`refused type`, `dropped`).

Agda runs with its heap bounded, 8G by default (`--heap`; a `-M` on the
command line, which wins over `GHCRTS`), and a run that exhausts the heap
is charged to the declaration Agda died in, as `HeapExhausted`, and
refused as above.  Without the bound one such run took 23 GB before the
system's OOM killer stopped it ([`recursors.md`][recursors], Agda's
positivity check).  To know which declaration that is, Agda runs with
`-v tc.decl:5`, which in 2.8.0 prints `Checking X.` and `Checked X.`
around each data type, record and function definition and prints nothing
for a postulate or a type signature, which Agda checks before it names
the definition.  So the checker's copy of the module puts a marker
definition, `scaffold-check-mark-<n> : Set₁`, before each declaration,
and reads the last name a run printed as follows:

+  a marker's: Agda died in the type of the declaration after it, a
   postulate or a definition's signature, and the type is refused;
+  a declaration's: Agda died in it, in a definition's clauses (the value
   is refused) or in a data type's or record's positivity check, which
   runs after its `Checked` line (the type is refused).

Charging the declaration named last without the markers refused innocent
declarations: on a probe whose blowup was in a signature, five of them,
one per run, while the culprit was only dropped with them (2026-11-09).  A
run past the time bound (`--timeout`, 600 s by default, the whole run's)
is an error that names the declaration in progress, since the bound is no
one declaration's.

The listing opens with three counts, the declarations that checked (and the
data types and records among them), the unfoldings beside the module's
theorems, and the recursors still defined by pattern matching with those the
termination checker refused, and says of an unfolding that it was `in vain`
when the declaration it was made for was refused or dropped all the same,
which the first later event at or beyond that declaration decides.  Since
[#31] the checker then puts the theorem back in its opaque block, so that no
later declaration sees a proof that helped nothing: before,
`Nat.modCoreGo_lt`'s three unfoldings in vain left `Nat.decLe`'s proofs
transparent, and the positivity check of `ByteArray.IsValidUTF8`, which
compares numerals through `Nat.decLe`, normalized through them until the
heap ran out ([`nat-operations.md`][nat-operations]).  The next declaration
that needs the theorem unfolds it again, and a module lists the unfoldings
of other modules' theorems made for its own declarations, so the count of
unfoldings may pass that of the module's theorems: 6 of 5 in the
`arithmetic` tree's `Init.Data.Nat.Div.Basic`, three theorems of
`Init.Prelude`, each unfolded for two of its declarations.  The loop's bound
follows from the same rule: a
declaration is postulated at most once and dropped at most once, and between
two such changes each theorem unfolds at most once, so the loop stops with
an error only past one of those counts, which a defect of the checker alone
can reach.  A first version of the bound allowed each theorem one unfolding
in all, and three theorems tried in vain by each of five definitions ran
past it (the review of [#86]).  A closure whose every
declaration is refused (`lcProof` as the root) gives a module with a header
and nothing else, which Agda and the checker both accept.  The fallback
re-emits the theorem transparently rather than putting the dependent in an
`opaque unfolding T` block, because the dependent is usually a definition,
which must stay transparent for its own dependents, and a definition inside
an `unfolding` block is opaque; the count is the same either way.  The
harness compares the listing with a golden one.

With every value printed, the recursors defined ([#19]) and the operation
table of [#31], the golden scaffolds stand as follows (`values` counts the
definitions, theorems and opaque constants of Lean's that are printed with
their values, recursors and the table's helpers not among them; a value is
`behind a refused type` when its own type was refused or its declaration
was dropped with one; a declaration is a declaration of the Agda module, a
data type or a record with its constructors being one, and a block of
recursors one; each refusal is counted under the issue its class belongs
to, as `translator/tests/refusal-classes.txt` assigns it and
`scripts/python/refusal_report.py` counts it, [`../performance.md`][performance]):

| Scaffold | Declarations | Data types and records | Values | Checked | Refused, by class | Behind a refused type | Theorems | Unfolded |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `list-reverse-reverse` | 34 | 6 | 21 | 21 | 0 | 0 | 10 | 0 |
| `nat-gcd-succ` | 261 | 23 | 201 | 199 | 2 ([#26] 1, [#31] 1) | 0 | 65 | 3, all in vain |
| `nat-gcd-self` | 329 | 24 | 266 | 260 | 6 ([#26] 1, [#27] 2, [#31] 3) | 0 | 103 | 9, all in vain |
| printing fixture | 388 | 42 | 295 | 293 | 2 ([#26] 1, [#31] 1) | 0 | 60 | 3, all in vain |
| `Fixtures.selected` | 30 | 6 | 17 | 17 | 0 | 0 | 0 | 0 |
| inductives fixture | 76 | 24 | 29 | 29 | 0 | 0 | 1 | 0 |
| `kinds` | 380 | 42 | 285 | 283 | 2 ([#26] 1, [#31] 1) | 0 | 64 | 4, 3 in vain |
| recursor fixture | 645 | 42 | 554 | 552 | 2 ([#26] 1, [#31] 1) | 0 | 122 | 3, all in vain |
| `quotients` | 18 | 2 | 8 | 8 | 0 | 0 | 5 | 0 |
| `arithmetic` | 496 | 36 | 410 | 403 | 7 ([#26] 1, [#27] 2, [#31] 4) | 0 | 174 | 9, all in vain |
| `arithmetic-lean` | 436 | 33 | 369 | 365 | 4 ([#26] 1, [#27] 3) | 0 | 154 | 0 |
| `strings` | 376 | 39 | 289 | 287 | 2 ([#26] 1, [#31] 1) | 0 | 64 | 5, 3 in vain |
| `Init.Core`'s inductive types | 545 | 145 | 246 | 244 | 2 ([#26] 1, [#31] 1) | 0 | 48 | 3, all in vain |

Every data type and record checks, `ByteArray.IsValidUTF8` among them
since [#31], and no refusal is a recursor's.  The refusals fall into three
classes, as follows:

+  two proofs of one proposition compared, `dif_pos` and `dif_neg`
   (`h₆ != hc₂`), which Lean accepts by definitional proof irrelevance
   ([#27]); under `--arithmetic lean`, `Nat.modCore_lt` too;
+  `K`-like reduction of `Eq.rec` on `h : α = α` in `eq_of_heq`, which
   Agda reduces only on `Eq.refl` and which the normalizer of [#26] is to
   make explicit;
+  the equations the operation table gives up ([#31],
   [`nat-operations.md`][nat-operations]): `Nat.modCoreGo_lt`, wherever
   `Init.Prelude`'s closure holds it, `Nat.div.go.eq_1`,
   `Nat.modCore.go.eq_1` and their private `fuel_congr._f`, and the
   arithmetic fixture's `bitwise_zero_left`.

The goldens of [#23] add a class beyond these
([`../performance.md`][performance]): binder information, which Lean's
kernel ignores and Agda does not, [#89]'s.  A second, one refusal of
`substructure-closure-le`'s loop, which judged an unfolding in vain because
a pass only dropped its dependent, went with [#100]'s fix to the loop.  `String`'s recursor, a third class
until [#88], now computes.
On the code before [#19] the same scaffolds checked 17, 142 and 183 of the
three corpus closures' values; the dated reports have those tables.

`Quot.lift` in `funext` was a class of its own until [#21]: with the
quotient's computation rules, `funext` checks in both gcd scaffolds, and
the rules change nothing else in their listings but the two declarations
they add.  `quotients`, the fixture of the rules, checks entirely, and its
listing with `--without-rewrite` refuses its four roots.

The fallback fired once, on `kinds`, for the pair written to make it fire
(`useAlias`, whose argument has type `Q alias` where `Q base` is
expected, which Lean accepts by proof irrelevance and Agda once `alias`
unfolds to `base`; the proposition is an equation, since a pair on `True`
is identified by Agda without any unfolding once [#18] declares `True` as
a record, whose eta rule makes any two of its elements equal, as Lean's
kernel does for a unit-like type).  Its unfolding in vain on the code
before [#19], at a `noConfusion` stuck on a postulated recursor, is gone.
Lean's kernel compares proofs by proof irrelevance before it unfolds a
theorem, so a term that relies on a theorem's unfolding is rare by
construction.  [`recursors.md`][recursors] has `Init.Core`'s whole
closure, against the runs of the dated reports
[`opaque-theorems`][report-opaque], which has the tables and classes of
the code before [#19] and [#21], and [`quotient-rules`][report-quot],
which has the same closure with the quotient's computation rules: they
fire for `funext`, `Quot.liftBeta`, `Quot.indBeta`, `Quot.liftIndepPr1`,
`Quotient.lift₂._proof_2`, `Quotient.rel.refl` and `Quotient.exact`, the
seven declarations whose kernel check reduces `Quot.lift` or `Quot.ind`,
and all seven check, with the recursors defined or not.

## Verification

`make test-translator` runs the following; the probes in the pull request
broke each rule in turn and showed which checks fail:

+  `tests/Printing.lean`: the precedence table, string literals printed
   as the kernel expands them (an escape, `""`, code points past ASCII),
   clause patterns, binder names, each `Expr` constructor, the lambda repairs and
   the three eta repairs, a telescope, qualified names, and the sharing pass's
   counting on the doubling of 2^20 leaves and its auxiliaries
   (kernel-checked, owned, printed in linear size);
+  `tests/Scaffold.lean`: on the fixture
   `tests/TranslatorTests/Input/Quotients.lean`, the two computation
   rules, each well typed and definitionally equal in the kernel to Lean's
   `Quot.liftBeta` or `Quot.indBeta`, their exact printed text, each after
   its primitive, `Quot.mk` and `Eq`, `Eq` declared the rewrite relation,
   and no rule in a closure without `Quot`; on the fixture
   `tests/TranslatorTests/Input/Kinds.lean`, the emission of each kind (a
   definition and an instance transparent, a theorem and an opaque
   constant in `opaque` blocks, a `partial` definition and its postulated
   companion, an axiom as a postulate, a class as a record and its
   recursor by its clause),
   the six refusals with their reasons and their absence from the module,
   the header's count, a closure with nothing to refuse, and the sharing
   pass leaving an `unsafe` declaration alone; also the mutual `partial`
   companions of the printing fixture, and on the fixture
   `tests/TranslatorTests/Input/Strings.lean` the table of literals (one
   definition per distinct literal, in `Init.Prelude`, its exact text,
   one definition for a literal two declarations hold), `String` a record
   with no `BUILTIN STRING`, and `String.ofList`, `Char.ofNat`,
   `List.utf8Encode`, `String.utf8EncodeChar` and `String.mk` transparent;
+  `PrintingLexical.agda`, which `tests/Printing.lean` writes: a binder
   built from every Agda keyword and sort name, which Agda checks;
+  nine scaffolds against golden trees in `tests/expected/scaffolds/`
   ([`modules.md`][modules]), type-checked module by module with
   `agda_check.py --refusals` against golden listings, one per module and
   their sums in `checked.txt`: the three core-Lean corpus entries, the
   printing fixture (`tests/TranslatorTests/Input/Printing.lean`, which
   prints every constructor, every visibility and every repair),
   `Fixtures.selected`, the inductive types' fixture of
   [`inductives.md`][inductives], the recursors' fixture of
   [`recursors.md`][recursors], `kinds`, whose golden `refusals.txt`
   names the six refused declarations and whose listings show the
   fallback, and `quotients`, whose four roots check, with a second set of
   listings of the same tree checked with `--without-rewrite`, which
   refuses all four; since [#88] also `strings`, whose round trips
   through `String.ofList` and `String.mk` check under the operation
   table; the scaffold of `Init.Core`'s inductive types, against its
   listings alone; and the declarations each scaffold's
   translator refuses, against a golden `refusals.txt` where one exists
   and required to be none otherwise;
+  `scripts/python/tests/test_scaffold_check.py`: the checker's parsing
   of every block shape, the fallback's trigger (only a theorem the message
   proper names, never the refused declaration itself), the transparent
   form, the postulate form, the `in vain` mark, a run in which the
   fake Agda names a theorem, the recursor blocks, termination refusals
   and heap bound of [`recursors.md`][recursors], and the removal of
   `REWRITE` pragmas, which leaves a rule a postulate under its label and
   `BUILTIN REWRITE` in place;
+  the scaffold of the printing fixture's whole module, mutual `partial`
   definitions included, whose types and recursors the refusal loop gets
   through (`--types-only`, under a 2G heap: with every body kept, the
   closure's heap refusals in `Init.Prelude` make the loop take more
   than 50 minutes).

`make scaffold-corpus` is the check over the corpus entries of `make
goldens` (nine of the twelve; the three largest Mathlib closures wait on
M2-15), which also checks the four `Init` fragments
([`../performance.md`][performance]); both need Mathlib's cache,
and the `goldens` workflow, not the pull-request job, runs them.

## Hand-off to the emitters

The printer exposes the following, all pure:

+  `Printer.type p e` prints a closed type; `Printer.term p e` a closed
   term with no expected type.
+  `Printer.clause p type value` prints a definition's clause, the value's
   leading lambdas as patterns; `Clause.render name` lays it out.
+  `Printer.telescope p type n` prints the first `n` binders of a type as
   a telescope and the rest of it in their scope; `renderTelescope` lays
   the binders out.  `printExpr`, `printAgainst` and `Scope.enter` work at
   the level below, for printing a constructor's type in the scope of its
   type's parameters.
+  `shareClosure env threshold closure` tabulates a closure's string
   literals and shares its subterms, and `addAuxiliaries env closure`
   returns the environment the printer needs for it.
+  Each call returns `PrintCounts`: repairs at the top and below,
   projections printed through a recursor, and projections printed as a
   record's field projection.
+  `Inductive.lean`, above the printer, declares a block of inductive
   types (`inductiveDecl`, from `blockMembers`), and
   `InductiveShape.lean`, below it, decides each type's shape
   ([`inductives.md`][inductives]).

It assumes the following of its callers:

+  Every constant an expression mentions is in the printer's environment,
   auxiliary definitions included.
+  The emitted Agda declares each constant under its `agdaIdent`, with the
   visibilities of its Lean type, since the printer passes arguments by
   the head's type.  A record field, a data constructor or a pattern-matching
   definition that changes a constant's visibilities breaks every
   application of it.
+  [#18] printed projections from records as field projections and
   declared every inductive type, `Nat` included; [#20] made definitions
   transparent and theorems opaque, and refuses `sorryAx` and `unsafe`;
   [#19] defined the recursors by pattern matching (`Core/Recursor.lean`),
   which `projectionAsRecursor` still uses for the types with one
   constructor that are not records, and through which those projections
   now compute.  [#21] left the quotient primitives postulates and added
   their computation rules beside them (`quotRule?`, `ruleItem`); an
   emitter that turns `Quot.lift` or `Quot.ind` into a definition must
   drop its rule, since a rewrite rule's left-hand side must not reduce.
+  The safe profiles cannot use the rules (`--safe` refuses
   `--rewriting`): the declarations that check only with them, which
   `agda_check.py --refusals --without-rewrite` finds, are where [#30]'s
   casts by the propositional rule must go.
+  The scaffold's golden listings measure that progress: a refusal that
   disappears is an emitter's success, and the listing should be
   regenerated with it.  A refusal that names a theorem is the fallback's,
   and its count is what [#20] asked to be reported.

[#17]: https://github.com/formalverification/lean2agda/issues/17
[#18]: https://github.com/formalverification/lean2agda/issues/18
[#19]: https://github.com/formalverification/lean2agda/issues/19
[#20]: https://github.com/formalverification/lean2agda/issues/20
[#21]: https://github.com/formalverification/lean2agda/issues/21
[#22]: https://github.com/formalverification/lean2agda/issues/22
[#23]: https://github.com/formalverification/lean2agda/issues/23
[#26]: https://github.com/formalverification/lean2agda/issues/26
[#27]: https://github.com/formalverification/lean2agda/issues/27
[#28]: https://github.com/formalverification/lean2agda/issues/28
[#30]: https://github.com/formalverification/lean2agda/issues/30
[#31]: https://github.com/formalverification/lean2agda/issues/31
[#44]: https://github.com/formalverification/lean2agda/issues/44
[#86]: https://github.com/formalverification/lean2agda/pull/86
[#88]: https://github.com/formalverification/lean2agda/issues/88
[#89]: https://github.com/formalverification/lean2agda/issues/89
[#100]: https://github.com/formalverification/lean2agda/issues/100
[report]: ../reports/printing-blowup-2026-10-12.md
[report-opaque]: ../reports/opaque-theorems-2026-10-13.md
[report-quot]: ../reports/quotient-rules-2026-11-08.md
[catalog-quot]: ../foundations/gap-catalog.md#quotients
[naming]: naming.md
[modules]: modules.md
[levels]: levels.md
[catalog-irrel]: ../foundations/gap-catalog.md#proof-irrelevance
[inductives]: inductives.md
[inductives-projections]: inductives.md#projections
[inductives-recursors]: inductives.md#recursors
[recursors]: recursors.md
[related]: ../related-work.md
[catalog-let]: ../foundations/gap-catalog.md#projections-and-let
[nat-operations]: ../foundations/nat-operations.md
[nat-operations-strings]: ../foundations/nat-operations.md#string-and-char
[performance]: ../performance.md
