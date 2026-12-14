<!-- File: docs/lean-findings.md -->

# Findings about Lean's internals

The register of everything this project finds questionable in Lean's
kernel, elaborator or tooling: a possible inconsistency, a trusted tool
that answers wrongly, an assumption a proof can make without saying so.
Every session that meets one adds an entry here with its evidence, as
`CLAUDE.md` asks, whether or not it is already known upstream; a
question asked and answered with nothing found is recorded too, so that
it is not asked again and is rerun when the pin moves.

Each entry has a number that never changes, a severity, how it was
found, the evidence and how to reproduce it, its upstream status, and
what it means for this project.  The severities are as follows:

+  **S0, kernel soundness**: the kernel accepts a proof of `False`, or a
   declaration it should reject.  Report upstream at once.
+  **S1, trust tooling**: a tool users rely on to see what a proof
   assumes (`#print axioms`, the exporter, Lake's checks) answers wrongly,
   so an assumption can go unseen.
+  **S2, surprising by design**: documented behavior that a translator or
   a reader can misread.  The trust escape hatches (`sorryAx`, the
   `native_decide` axioms, the native-reduction family, the compiler's
   `lc*` axioms, `partial`, `implemented_by`, `unsafe`) are catalogued in
   the gap catalog's entry [`trust-escape-hatches`][catalog-hatches]; an
   entry here adds only what a measurement found.
+  **Checked**: a question that was asked and answered with nothing
   wrong found.

The entries so far are as follows; none is S0.  A session that adds an
entry adds its row here too.

| Entry | Severity | Finding |
| --- | --- | --- |
| LF-1 | S1 | `#print axioms` omits axioms behind an inductive type, `sorryAx` included |
| LF-2 | Checked | in `import Mathlib`, nothing safe rests on an unsafe axiom, and nothing on `sorryAx` |
| LF-3 | Checked | the kernel's safety separation holds over `import Mathlib`; `_unsafe_rec` is `partial` |
| LF-4 | S2 | `proofIrrelevance := false` leaves proofs in arguments identified |
| LF-5 | S2 | injectivity of constructors of parameterized or indexed types rests, unseen, on UIP on a universe |
| LF-6 | Checked | `Nat.gcd`'s equation needs no K-like reduction at the pin |
| LF-7 | S2 | two Mathlib lemmas rely, unseen, on K-like reduction and structure eta |
| LF-8 | Checked | flattening closure groups with `Array.append` does not copy every prefix |
| LF-9 | S2 | hygienic names printed without escapes fail the name-literal decoder |
| LF-10 | S2 | `by_cases` makes a proof classical without saying so, `Finset.image` among them |
| LF-11 | S2 | lean4export gives terms that differ only in binder information one record |
| LF-12 | Checked | the kernel's diagnostics name exactly the declarations that need the quotient's computation rules |
| LF-13 | S2 | Lake does not track a file that `include_str` reads |
| LF-14 | S2 | `testDriver` cannot name an executable whose name has a hyphen |
| LF-15 | Checked | the kernel's counters bound the uses of an accelerated operation's definition, and match Agda's refusals for `Nat.sub` |
| LF-16 | Checked | the kernel expands a string literal to Lean's own `toExpr` of its code points, and what that names holds no literal |
| LF-17 | S2 | `"a" = String.mk ['a']` by `rfl` rests, unseen, on proof irrelevance between two abstracted proofs |
| LF-18 | Checked | the kernel accepts every instance of `Init`'s constants at zero and successor levels, with levels rewritten to a normal form |
| LF-19 | S2 | `addDeclCore` reports success for a private name whose user name is taken, and drops the declaration |

## LF-1: `#print axioms` omits axioms behind an inductive type, `sorryAx` included

+  **Severity**.  S1.  The kernel checked every declaration involved; the
   audit of what they assume is what goes wrong.
+  **Found**.  2026-10-08, by the axiom atlas ([#11], pull request [#71]),
   at Lean v4.33.1 and Mathlib v4.33.1.
+  **What**.  `Lean.collectAxioms`, which `#print axioms` calls, caches the
   axioms of a constant it reaches while one of that constant's own
   dependencies is still being visited, counting the dependency as having
   none.  The cycles where this happens are an inductive type and its
   constructors (a constructor's type mentions its type, and the type
   depends on its constructors) and mutually recursive definitions, such as
   the `_unsafe_rec` companions of mutual `partial def`s.  Since Lean
   v4.30.0 every `.olean` stores, for its exported declarations, axioms
   computed this way, and a module that imports it trusts the table instead
   of walking the bodies, so the omission depends on hash order and
   outlives the module.  A query in the defining module is right; one from
   an importing module can be wrong.
+  **It hides `sorry`**.  The upstream report shows `Classical.choice`
   hidden.  The same two files with `sorry` in place of the choice, under
   the pinned Lean (2026-10-08), as follows:

   ```lean
   -- A.lean
   def pick : Nat := sorry

   structure S9 where
     x : Fin (pick + 1)

   #print axioms S9        -- 'S9' depends on axioms: [sorryAx]
   ```

   ```lean
   -- B.lean
   import A

   theorem usesS9 (_ : S9) : True := trivial

   #print axioms S9        -- 'S9' does not depend on any axioms
   #print axioms S9.mk     -- 'S9.mk' depends on axioms: [sorryAx]
   #print axioms usesS9    -- 'usesS9' does not depend on any axioms
   ```

   Run in the Nix shell as `lean -o A.olean A.lean`, then `LEAN_PATH=.
   lean B.lean`.  Only `A.lean` warns "declaration uses `sorry`", so a
   reader of `B` sees neither a warning nor an axiom.
+  **Could it hide a proof of `False`?**  Not that we have found.  What
   it hides is a dependence that passes through an inductive type's name,
   such as a statement about `S9`.  A proof that uses an axiom's content
   has to build or take apart a value with a constructor or a recursor,
   and in every case seen those constants' own entries were right, since
   their types mention the fields directly.  This is an argument, not a
   proof; until upstream fixes the cache, `#print axioms` on an imported
   declaration is not evidence that it is free of `sorry`.
+  **Measured at Mathlib scale**.  Over the 771,129 constants of `import
   Mathlib`, `collectAxioms` gives 1,837 an incomplete axiom set, 550 of
   them Mathlib's, and 532 Mathlib constants would get the wrong tier.  It
   never reports an axiom that is not there.  At the pin the axiom it omits
   is always `propext`, `Quot.sound` or `Classical.choice`, never `sorryAx`
   or a compiler axiom.  The 383 places where an omission starts are 267
   constructors, 107 inductive types and 9 definitions; the one definition
   examined, `Mathlib.Tactic.Ring.Common.ExBaseNat.evalPos._unsafe_rec`, is
   the companion of a `partial def` in a mutual block, and its safety is
   `partial` (LF-3).  The atlas's report,
   [`reports/atlas-mathlib-v4.33.1-0df444a.md`][report], has the numbers.
+  **Upstream**.  Lean issue [lean4#15226] (opened 2026-09-19 by someone
   outside this project, open on 2026-10-08), with the mechanism, the
   reproduction for `Classical.choice`, and the versions affected (v4.30.0
   on).  A maintainer called the inconsistency "not nice" but "arguably
   neither result is wrong".  Pull request [lean4#15385] (open) treats each
   inductive block as one unit and says that cycles of `unsafe` and
   `partial` definitions stay out of its scope, which is where the 9
   definitions above fall.  This project has filed nothing upstream; the
   `sorry` case and the Mathlib-scale counts are not in the issue.
+  **What the project does**.  The atlas computes exact axiom sets by
   reachability over the edges `collectAxioms` follows, records in
   `lean_omits` what Lean leaves out, and stops if Lean ever reports an
   axiom the graph does not reach ([`../atlas/README.md`][atlas-readme]).
   `make atlas` checks the corpus's axioms, which `#print axioms`
   printed, against the exact sets; none of the twelve entries is
   affected.  When the pin moves, compare the count of nonempty
   `lean_omits` with this one.

## LF-2: in `import Mathlib`, nothing safe rests on an unsafe axiom, and nothing on `sorryAx`

+  **Severity**.  Checked.
+  **Found**.  2026-10-08, from the atlas's exact axiom sets at Lean
   v4.33.1 and Mathlib v4.33.1, over all 771,129 constants of `import
   Mathlib`.
+  **What was asked**.  The compiler's axiom `lcProof : ∀ {α : Prop}, α`
   proves anything, and 242 constants depend on it.  Can a theorem, or
   any declaration the kernel treats as safe, reach it or another axiom
   outside the standard three?
+  **The answer**.  No.  Every constant that depends on one of the eight
   `unsafe` compiler axioms (`lcProof`, `lcCast`, `lcAny`, `lcErased`,
   `lcUnreachable`, `lcVoid`, `isScalarObj`, `Quot.lcInv`) is itself
   `unsafe`: 241 definitions and the axioms themselves, among them
   Mathlib's 41 (`Real.instRepr`, `Part.unwrap`, `Quot.unquot` and the
   floating-point arithmetic of `Mathlib.Data.FP.Basic`).  No theorem is
   T3.  The only safe T3 constants are `sorryAx`, `Lean.trustCompiler`,
   `Lean.ofReduceBool`, `Lean.ofReduceNat`, and the opaque
   `Lean.reduceBool` and `Lean.reduceNat`, the native-reduction family.
   `sorryAx` has no dependent but itself, and no `native_decide` axiom
   exists.
+  **To rerun**.  `make atlas`, then filter the records on `tier`,
   `unsafe` and `axioms`.

## LF-3: the kernel's safety separation holds over `import Mathlib`, and `_unsafe_rec` is `partial`

+  **Severity**.  Checked, with a correction to the project's documents.
+  **Found**.  2026-10-08, by `atlas/probes/Safety.lean`
   ([`../atlas/README.md`][atlas-readme], "Probes") at Lean v4.33.1 and
   Mathlib v4.33.1, over all 771,129 constants of `import Mathlib`.
+  **What was asked**.  The kernel checks a declaration once, when it is
   added; a module that imports an `.olean` does not check its
   declarations again.  A safe declaration may use only safe ones, and a
   `partial` one no `unsafe` one, or a proof could rest on code the kernel
   never checked for termination or at all.  Does every constant of the
   environment respect that?
+  **The answer**.  Yes.  By `DefinitionVal.safety` (and
   `ConstantInfo.isUnsafe` for the other kinds), 766,708 constants are
   safe, 3,707 `partial` and 714 `unsafe`.  None of the 770,415 safe or
   `partial` ones uses, in its type, its value or its constructors, a
   constant it may not.  As a control, the same scan counts 141,293 uses
   of safe constants by `partial` ones and 15,635 by `unsafe` ones, so it
   does see edges between safeties.
+  **The correction**.  All 3,649 `_unsafe_rec` companions have safety
   `partial`, not `unsafe`, so `ConstantInfo.isUnsafe` does not flag them.
   The atlas's documents said `unsafe` and were corrected, and so was
   the gap catalog's `trust-escape-hatches` entry, which said that a
   `partial def` gets "an `unsafe` companion".  The atlas's `partial`
   field is unaffected: it flags the `opaque` constant, by its companion.

## LF-4: `proofIrrelevance := false` leaves proofs in arguments identified

+  **Severity**.  S2.  The elaborator is not trusted; the kernel has
   definitional proof irrelevance as a rule of Lean's theory and is
   unaffected.
+  **Found**.  2026-10-08, by issue [#7]'s session (pull request [#70]),
   looking for a way to make Lean say where a proof relies on
   definitional proof irrelevance; reproduced by issue [#11]'s session at
   Lean v4.33.1.
+  **What**.  `Meta.Config.proofIrrelevance`, documented as "Enables proof
   irrelevance at `isDefEq`", does not switch it off everywhere.  With it
   `false`, `isDefEq h₁ h₂` fails for two proofs of one proposition, but
   `isDefEq (h₁ = h₁) (h₁ = h₂)` still succeeds, since proofs in argument
   position are compared another way.  The file that shows it, run with
   `lake env lean` (it needs only `import Lean`), is as follows:

   ```lean
   import Lean
   open Lean Meta

   #eval show MetaM Unit from do
     withLocalDeclD `p (mkSort Level.zero) fun p => do
     withLocalDeclD `h1 p fun h1 => do
     withLocalDeclD `h2 p fun h2 => do
       let e1 ← mkEq h1 h1
       let e2 ← mkEq h1 h2
       for pi in [true, false] do
         withConfig (fun c => { c with proofIrrelevance := pi }) do
           IO.println s!"{pi}: {← isDefEq h1 h2} {← isDefEq e1 e2}"
   ```

   It printed `true: true true` and `false: false true`.
+  **What it means here**.  The elaborator cannot be made to report where
   a proof needs definitional proof irrelevance, which Agda lacks without
   `--prop`; the normalizer, Lean4Less, which makes those uses explicit
   casts, is the instrument instead (the gap catalog's
   `proof-irrelevance` entry).
+  **Upstream**.  Not reported; no Lean issue was searched for yet.

## LF-5: injectivity of constructors of parameterized or indexed types rests, unseen, on uniqueness of identity proofs on a universe

+  **Severity**.  S2.  It is Lean's design, not a defect: Lean's theory
   proves uniqueness of identity proofs for every type, by definitional
   proof irrelevance and K-like reduction (the gap catalog's
   [`k-and-uip`][catalog-k] entry).  What the measurement adds is that
   `#print axioms` cannot show it, and how far it reaches.
+  **Found**.  2026-10-08, by issue [#8]'s session (pull request [#69]);
   issue [#7]'s session met the same use in its gcd entries.  Reproduced
   by issue [#11]'s session at Lean v4.33.1 and Mathlib v4.33.1.
+  **What**.  `eq_of_heq : a ≍ a' → a = a'` is proved, with
   `pp.proofs true`, as follows:

   ```lean
   fun {α} {a a'} h =>
     have this := fun x x_1 x_2 x_3 h₁ =>
       HEq.rec (motive := fun x_4 x_5 x_6 => ∀ (h : x = x_4), cast h x_2 = x_5) (fun x_4 => rfl) h₁;
     this α α a a' h rfl
   ```

   The case `fun x_4 => rfl` has type `∀ (h : x = x), cast h x_2 = x_2`
   for `x : Sort u`, and `cast h x_2` reduces to `x_2` only by K-like
   reduction of `Eq.rec` on the variable `h`: uniqueness of identity
   proofs on a universe (Coq's `JMeq_eq`), which univalence refutes,
   since `not` gives `Bool = Bool` a second proof.  The kernel accepts
   `example (α : Sort u) (h : α = α) (a : α) : cast h a = a := rfl`, and
   its diagnostics count `[(Eq.rec, 2)]` when it re-checks `eq_of_heq`
   (the `#k_reductions` probe of the `querying-a-pinned-mathlib` skill;
   its two controls each count one `Eq.rec`, so the count alone is not
   conclusive, and the term above is the evidence).  Yet `#print axioms`
   says "does not depend on any axioms" for `eq_of_heq`,
   `Option.some.inj` and `Nat.noConfusion`.
+  **How far it reaches**.  Every `<T>.noConfusion` definition, the
   source of constructor injectivity and disjointness, was scanned for a
   use of `eq_of_heq` in its value.  Under `import Lean`, 667 of 2,610
   use it; under `import Mathlib`, 2,412 of 4,494.  In both, those are
   exactly the inductive types with parameters or indices
   (`numParams + numIndices > 0`).  So every injectivity or
   disjointness proof for a constructor of such a type goes through it.
+  **What it means here**.  A mechanical translation of such a lemma to
   profile CC or CU has no counterpart for `eq_of_heq`, which needs K;
   the hand translations avoid it by proving injectivity with Agda's own
   pattern matching ([#69]'s `corpus/multiset-map-map/notes.md` prints
   the probe).  The atlas's tiers do not see it, since it is no axiom.
+  **Upstream**.  Known design; nothing to report.

## LF-6: `Nat.gcd`'s defining equation needs no K-like reduction at the pin

+  **Severity**.  Checked, with a correction to a claim from outside the
   project that the roadmap relied on.
+  **Found**.  2026-10-08, by issue [#7]'s session (pull request [#70]), at
   Lean v4.33.1.
+  **What was asked**.  Lean4Less's README says that "for the equation
   `Nat.gcd (succ y) x = Nat.gcd (mod x (succ y)) (succ y)` to hold
   definitionally in Lean, the typechecker must use K-like reduction", and
   gives that as its reason for not treating `Nat.gcd` as a kernel primitive.
   Issue [#7] expected the corpus entry `nat-gcd-succ` to show it.
+  **The answer**.  Not at the pin.  The paragraph dates from 2025-01-12, when
   Lean's release was v4.15.0.  Since v4.27.0 a definition by well-founded
   recursion on a `Nat` measure compiles through the fuel-based
   `WellFounded.Nat.fix`, while the source of `Nat.gcd` is unchanged.  At
   v4.33.1 the kernel rejects `Eq.refl` as a proof of the equation over
   variables, so the equation is not definitional at all, and `Nat.gcd_succ` is
   a theorem through `funext`.  Re-checking the 192 theorems and definitions of
   its closure in the kernel with its diagnostics on, only `eq_of_heq` (LF-5)
   reduces a recursor that admits K-like reduction; computing `Nat.gcd._unary`
   on literals reduces only `Nat.rec`, `Bool.rec`, `Decidable.rec` and
   `PSigma.rec`.  A hand-written copy compiled the old way,
   `WellFounded.fix Nat.lt_wfRel.wf` on the same step, satisfies the equation
   by `Eq.refl` with one `Acc.rec` step and no reduction of a recursor that
   admits K.  Its two sides then differ only in their `Acc` arguments, so proof
   irrelevance identifies them, not K-like reduction.  The README's conclusion,
   that the equation fails in Lean⁻, which has neither rule, does not depend on
   which of the two Lean used.
+  **To rerun**.  The two probes printed in the Remarks of
   [`corpus/nat-gcd-succ/notes.md`][gcd-succ-notes].
+  **Upstream**.  Nothing filed.  Whether Lean4Less still refuses `Nat.gcd` at
   the pin needs a run of Lean4Less, whose own toolchain (v4.28.0-rc1) is past
   v4.27.0; that is M3-1 ([#26]).

## LF-7: two Mathlib lemmas rely, unseen, on K-like reduction and structure eta

+  **Severity**.  S2.  Both are rules of Lean's theory, not defects; LF-5 makes
   the same point for `eq_of_heq`, and this entry adds two uses written in
   Mathlib's own proofs.
+  **Found**.  2026-10-08, by issue [#7]'s session (pull request [#70]), at
   Lean v4.33.1 and Mathlib v4.33.1, in the closure of `Lists'.Subset.refl`.
+  **What**.  `#print axioms` prints `[propext]` for each of the following two
   lemmas of `Mathlib.SetTheory.Lists`, and neither rule shows:
   +  `Lists'.of_toList` generalizes the index of `Lists' α true` to
      `∀ b (h : true = b)`, because Lean's `induction` tactic needs a variable
      index, and transports along `h`.  In the cases `nil` and `cons'`,
      `h : true = true` is a bound variable, and the kernel reduces the
      transport only by K-like reduction.  Its diagnostics count ten `Eq.rec`
      reductions while re-checking the lemma; the term is the evidence, since
      the count includes ordinary reductions too.
   +  `Lists'.to_ofList` holds at `head :: tail` only because the kernel
      expands the variable `head : Lists α` into `⟨head.1, head.2⟩`, structure
      eta for `Sigma`.  The elaborator's checker rejects it with
      `etaStruct := .none`, as it rejects a control (`x = ⟨x.1, x.2⟩ := rfl` on
      a sigma type); no other theorem or definition in the closures of [#7]'s
      four corpus entries needs it.
+  **Could it prove `False`?**  No.  Uniqueness of identity proofs on `Bool` is
   harmless, since `Bool` has decidable equality and Hedberg's theorem proves
   it without K, and structure eta is consistent.  What it affects is
   translation: under `--cubical-compatible` the corpus's Agda replaces the
   K-like step by agda-stdlib's `Decidable⇒UIP` for `Bool`, and Agda's records
   have eta.
+  **To rerun**.  The notes of `lists-subset-refl`
   ([`corpus/lists-subset-refl/notes.md`][lists-notes]), which use the probes
   printed in `nat-gcd-succ`'s notes.
+  **Upstream**.  Known design; nothing to report.

## LF-8: flattening closure groups does not copy every prefix

+  **Severity**.  Checked.
+  **Found**.  2026-10-11, while evaluating Copilot's performance comment
   on pull request [#73], at Lean v4.33.1.
+  **What was asked**.  Does
   `closure.groups.foldl (· ++ ·) #[]` copy the accumulated array for
   every group, making `Closure.declarations` quadratic?
+  **The answer**.  No.  The pinned [`Array.append` implementation][array-basic]
   folds `push` over its second argument.  Lean's `Array.flatten` uses
   the same outer fold as this API.  The native code for
   `Closure.declarations` passes its accumulator to `Array.append`
   without retaining a reference to the old prefix, allowing the
   runtime to update the buffer in place.  The pinned
   [`lean_array_push` implementation][array-runtime] checks exclusive
   ownership (a single reference) and reuses the buffer when capacity
   remains.  On expansion, `lean_copy_expand_array` grows capacity to
   `(capacity + 1) * 2`.  This geometric growth gives amortized linear
   work in the group and declaration counts; the measurements below
   check the practical behavior rather than establish that bound.
+  **Evidence**.  The native [`FlattenBenchmark.lean`][flatten-benchmark]
   calls the actual API from the compiled `Core/Types` object, using
   one declaration per group and checking its names and order against
   an explicit nested `push` loop.  Thirty-two flattenings per size
   gave the following averages in milliseconds in run `flatten-r1`:

   | Groups | Current API | Explicit pushes |
   | --- | --- | --- |
   | 25,000 | 0.266 | 0.300 |
   | 50,000 | 0.714 | 0.801 |
   | 100,000 | 1.105 | 1.267 |
   | 200,000 | 2.140 | 2.972 |
   | 400,000 | 4.768 | 5.723 |

   Runs `flatten-r2` and `flatten-r3` repeated the same sizes.  Increasing
   the group count from 100,000 to 400,000 multiplied the API's time by
   4.31, 4.66, and 5.36 in the three runs.  These are scaling checks,
   rather than a performance guarantee for the whole translator.
   A positive control retains every prefix and therefore forces
   copy-on-write: at 2,000, 4,000, and 8,000 groups, run `flatten-r1`
   took 7.55, 60.32, and 1,799.15 ms.  Retaining those prefixes also
   increases memory pressure, so these timings are a copying control,
   rather than a measurement of a quadratic exponent.  Timing varies
   with machine load; the first run's one-, five-, and fifteen-minute
   system load averages were 4.02, 7.16, and 5.94.
+  **To rerun**.  From the repository root inside `nix develop`, use the
   following commands.  Compilation and execution write only to `/tmp`;
   the probe is a manual benchmark, outside the CI timing gates.

   ```sh
   make lean-build
   cd translator
   lake env lean scripts/FlattenBenchmark.lean -c /tmp/FlattenBenchmark.c
   lake env leanc -O3 -o /tmp/FlattenBenchmark /tmp/FlattenBenchmark.c \
     .lake/build/ir/Lean2Agda/Core/Types.c.o.export
   /tmp/FlattenBenchmark
   ```

+  **Upstream**.  Documented behavior; no defect to report.  The review
   comment was answered with the pinned source and measurements.
+  **What the project does**.  Keep the current flattening implementation.
   Recheck the source and scaling when the Lean pin changes.

## LF-9: hygienic printed names fail the name-literal decoder

+  **Severity**.  S2.  The printer documents that not every name round-trips.
+  **Found**.  2026-10-11, while checking the atlas population for [#16],
   at Lean v4.33.1 and Mathlib v4.33.1 (`0df444a`).
+  **What**.  `Name.toString` disables string-component escaping for names
   with macro scopes.  The atlas therefore prints names such as
   `Aesop.option._@.Aesop.Check.1191392668._hygCtx._hyg.3` without quoting
   `_@`.  `Syntax.decodeNameLit` rejects that printed form.  Even when
   decoding succeeds, arbitrary names need not retain their component
   structure: a macro-scoped string component containing a dot prints as
   multiple components.  Inaccessible names such as `x✝` can fail decoding
   as well.  These behaviors are in the pinned [name printer][name-printer].
+  **Evidence**.  The first atlas injectivity run stopped at the Aesop name
   above.  The atlas test now uses a structural fallback only for names
   satisfying `Name.hasMacroScopes`, followed by an exact printed-string
   check.  Run `naming-atlas-probe-2026-10-11` compared that decoder with
   every original structured name in `import Mathlib`: all 771,129
   imported constants round-tripped at this pin.  This is a population
   result, not a general guarantee about the printed representation.
+  **To rerun**.  After `make lean-cache`, run the following in the Nix shell:

   ```sh
   cd translator
   lake exe naming-atlas-probe
   ```

   [`NamingAtlasProbe.lean`][name-probe] loads the environment as native
   code with imported initializers enabled.  An earlier `#eval` attempt
   printed the count but then encountered an invalid-environment-extension
   panic during elaboration; that attempt is not the successful run.
+  **Upstream**.  Documented behavior; no defect is alleged or reported.
+  **What the project does**.  Encode constructors directly in the pure
   naming core and store tagged components in reverse maps.  Rerun the
   original-name probe when the atlas pin changes.

## LF-10: `by_cases` makes a proof classical without saying so

+  **Severity**.  S2.  `#print axioms` reports the dependency correctly;
   what goes unseen is where it comes from, since nothing in the source
   names classical logic.
+  **Found**.  2026-10-11, by the first part of issue [#9]'s session, at
   Lean v4.33.1 and Mathlib v4.33.1, tracing where `Classical.choice`
   enters `Finset.card_image_of_injective`
   ([`corpus/finset-card-image/notes.md`][finset-notes]).
+  **What**.  Lean core's `by_cases h : e` expands to
   `open Classical in refine if h : e then ?pos else ?neg`
   (`src/Init/ByCases.lean` at v4.33.1).  When a `Decidable e` instance
   is in scope, the `if` uses it; when none is, it takes
   `Classical.propDecidable` and the proof becomes T2.  The same two
   proofs differ only in the instance in scope, as follows:

   ```lean
   import Init.Data.List.Perm

   theorem withInstance (n m : Nat) : n = m ∨ n ≠ m := by
     by_cases h : n = m
     · exact Or.inl h
     · exact Or.inr h

   theorem withoutInstance {α : Type} (a b : α) : a = b ∨ a ≠ b := by
     by_cases h : a = b
     · exact Or.inl h
     · exact Or.inr h

   #print axioms withInstance       -- does not depend on any axioms
   #print axioms withoutInstance    -- [propext, Classical.choice, Quot.sound]
   #print axioms List.perm_iff_count
   ```

   The last prints `[propext, Classical.choice, Quot.sound]`: core's
   `List.perm_iff_count` (`Init.Data.List.Perm`), stated under
   `[BEq α] [LawfulBEq α]`, splits with `by_cases h : b = a`, and no
   `Decidable (b = a)` instance is in scope there.
+  **How far it reaches**.  `List.Perm.dedup` proves its permutation
   through `List.perm_iff_count`, and `Multiset.dedup` is a lift whose
   respect proof is `List.Perm.dedup`.  So `#print axioms Finset.image`
   prints `Classical.choice`, though the function `image` computes uses
   only its `DecidableEq` argument, and every Mathlib statement that
   mentions `Finset.image` mentions a T2 constant.  A classification of
   statements by the axioms of the constants they mention would call all
   of them classical.
+  **What it means here**.  Issue [#39]'s detection has to look for
   classical instance terms in statements, not at axiom sets, and the
   atlas could record, for a T2 definition, whether `Classical.choice`
   reaches its value only through proofs.  The corpus entry proves the
   lemmas involved constructively, splitting on the given decidable
   equality.
+  **Upstream**.  Documented behavior; nothing to report.

## LF-11: lean4export gives terms that differ only in binder information one record

+  **Severity**.  S2.  The kernel ignores binder information, so nothing
   an export is checked against changes; what goes wrong is the binder
   information a reader of the export sees.
+  **Found**.  2026-10-12, by issue [#17]'s session, reading lean4export
   at tag v4.33.0 for the meaning of its record count, at Lean v4.33.1.
+  **What**.  lean4export keys the expressions it has written by a
   `HashMap Expr Nat` ([`Export.lean`, line 38][export-visited]).  Its
   equality is Lean's `BEq Expr`, which is `Expr.eqv`, alpha-equivalence;
   the documentation of `Expr.eqv` says "Binder annotations are ignored"
   ([`Expr.lean`, lines 804 to 812][expr-eqv]).  Two subterms that differ
   only in binder names or binder information therefore get one record,
   and that record carries the names and the information of the one met
   first.  The format
   records binder information on every `lam` and `forallE` record
   ([`format_ndjson.md`][export-format]), so a consumer has no sign that
   it is not the term's own.
+  **Evidence**.  A module declaring
   `def implicitFirst : {α : Type} → α → α := fun {α} a => a` and then
   `def explicitFirst : (α : Type) → α → α := fun α a => a`, exported with
   both names, gives `explicitFirst` a `def` record whose type and value
   are records 4 and 6, the same as `implicitFirst`'s, and those records
   say `"binderInfo":"implicit"`: the export states
   `explicitFirst : {α : Type} → α → α`.
+  **To rerun**.  Put the two definitions, in a `namespace BinderProbe`,
   in `translator/tests/TranslatorTests/Input/BinderProbe.lean`, then run
   the following in the Nix shell from `translator/`, and delete the file:

   ```sh
   lake build TranslatorTests.Input.BinderProbe
   lake exe lean4export TranslatorTests.Input.BinderProbe -- \
     BinderProbe.implicitFirst BinderProbe.explicitFirst
   ```

+  **Upstream**.  Not reported.  The dedup is a deliberate use of
   `Expr.eqv`; whether the format should say so, or key by `Expr.equal`,
   is lean4export's call.
+  **What the project does**.  The printer reads binder information from
   the environment, never from an export, and the sharing pass keys
   subterms by `ExprStructEq` (`Expr.equal`), which keeps binder names and
   information.  The corpus's `term.ndjson` files are references for the
   hand translations, whose binder information is not read from them.  An
   export's record count, which `docs/reports/printing-blowup-2026-10-12.md`
   uses as the measure of a term's size, counts subterms up to binder names
   and information.

## LF-12: the kernel's diagnostics name exactly the declarations that need the quotient's computation rules

+  **Severity**.  Checked.
+  **Found**.  2026-11-08, by issue [#21]'s session, at Lean v4.33.1 and
   Agda 2.8.0.
+  **What was asked**.  Whether the reduction counters of the kernel's
   diagnostics (`Kernel.Environment.enableDiag`, `unfoldCounter`) are a
   trustworthy record of where Lean's kernel applies the computation rules
   of `Quot.lift` and `Quot.ind`, which the safe profiles must replace by
   casts ([#30]), or whether a declaration can rely on a rule without the
   counters showing it.
+  **The answer**.  They agree with an independent measurement.  The profile
   U scaffold states the two rules as Agda rewrite rules, and
   `scaffold_check.py --without-rewrite` checks it again without them; the
   declarations Agda then refuses in addition are exactly those whose
   kernel re-check counts a reduction of `Quot.lift` or `Quot.ind`: `funext`
   in the two gcd closures, `Multiset.map_map` and `funext` in the corpus
   entry, seven declarations of `Init.Core` (`funext`, `Quot.liftBeta`,
   `Quot.indBeta`, `Quot.liftIndepPr1`, `Quotient.lift₂._proof_2`,
   `Quotient.rel.refl`, `Quotient.exact`), and the four theorems of the
   test fixture, with no declaration on one side only.  One caveat: of
   twelve runs of the probe, eleven gave this list and the first, made
   while nine `lake exe` processes and a `lake build` started in the same
   package, listed only `funext` and `Quotient.rel.refl`; three runs under
   the same condition did not reproduce it, so the cause is unknown, and
   the agreement above rests on the eleven.
+  **To rerun**.  The probe printed in the Remarks of
   [`reports/quotient-rules-2026-11-08.md`][report-quot], and the two
   checker runs its To rerun section lists.
+  **Upstream**.  Nothing filed: the short run could not be reproduced.

## LF-13: Lake does not track a file that `include_str` reads

+  **Severity**.  S2.  Lake documents `input_file` targets and `needs` as
   the way to make a module depend on a file; nothing says that
   `include_str` alone leaves the dependency unrecorded, and a reader can
   take a successful `lake build` for an up-to-date one.
+  **Found**.  2026-11-08 and 2026-11-09, while giving the translator a
   version for issue [#25], at Lean v4.33.1 (Lake 5.0.0).
+  **What**.  `include_str "VERSION"` is a term elaborator that reads the
   file when the module is compiled.  Lake's trace of the module covers its
   source, its imports and its options, not the files its elaborators
   read, so after the file changes `lake build` reports success, rebuilds
   nothing, and the compiled string is the old one.  An `[[input_file]]`
   target for the file, named in `needs` of the target that builds the
   module, puts the file's hash in the module's trace, and a change to the
   file rebuilds the module.
+  **Evidence**.  In the translator's own package, with
   `translator/Main.lean` reading `VERSION` by `include_str` (this
   branch's layout): with the executable's `needs = ["version"]`, changing
   `VERSION` from `0.1.0` to `0.1.1` rebuilt `Main`, its object file and
   the executable (three jobs, about two seconds), and
   `lean2agda --version` printed `0.1.1`; with the `needs` line deleted,
   changing it to `0.1.2` gave "Build completed successfully" and the
   binary still printed `0.1.1`; with the line restored, the next
   `lake build` rebuilt `Main` and printed `0.1.2`.  Scratch packages
   showed the same with `needs` on an executable whose root belongs to no
   library (2026-11-08, when the issue was planned), and with `needs` on a
   library one of whose modules does the `include_str` (2026-11-09).
+  **To rerun**.  In a scratch copy of `translator/`, delete the line
   `needs = ["version"]` from `lakefile.toml`, then run the following in
   the Nix shell:

   ```sh
   lake build lean2agda && .lake/build/bin/lean2agda --version
   echo 0.9.9 > VERSION
   lake build lean2agda && .lake/build/bin/lean2agda --version   # still the old version
   ```

+  **Upstream**.  Not reported; `input_file` is the documented remedy.
+  **What the project does**.  The executable `lean2agda` needs the input
   file `version`, and `translator/tests/run.sh` checks that
   `lake exe lean2agda --version` names the line of `VERSION`, so a lost
   `needs` fails the harness.  Any later `include_str` of a tracked file
   gets an input file of its own.

## LF-14: `testDriver` cannot name an executable whose name has a hyphen

+  **Severity**.  S2.  A configuration defect with no effect on what is
   built or checked; it fails loudly.
+  **Found**.  2026-11-09, while choosing `lake test`'s driver for issue
   [#25], at Lean v4.33.1 (Lake 5.0.0).
+  **What**.  In `lakefile.toml`, an executable declared as
   `name = "unit-tests"` builds and runs with `lake exe unit-tests`, but
   `testDriver = "unit-tests"` fails with "invalid test driver: unknown
   script, executable, or library 'unit-tests'".  Lake decodes a target's
   `name` with `stringToLegalOrSimpleName`
   ([`Load/Toml.lean`, line 447][lake-toml-name]), which falls back to
   `Name.mkSimple` when `String.toName` gives the anonymous name, as it
   does for a string that is not an identifier
   ([`Util/Name.lean`, lines 24 and 25][lake-name]); the test driver is
   looked up with `driver.toName` alone
   ([`CLI/Actions.lean`, lines 75 to 87][lake-test-driver]), the anonymous
   name, which matches nothing.  `testDriver = "«unit-tests»"` works, and
   so does a name with no hyphen.
+  **Evidence**.  A scratch package with an executable `unit-tests`:
   `testDriver = "unit-tests"` and `"pkg/unit-tests"` both failed as
   above, and `"«unit-tests»"` ran the executable.
+  **Upstream**.  Not reported.  The lint driver goes through the same
   `resolveDriver` and lookup, so it is likely to behave the same; that was
   not run.
+  **What the project does**.  The test executable is `unittests`, with
   no hyphen, and `translator/lakefile.toml` says why.

## LF-15: the kernel's counters bound the uses of an accelerated operation's definition

+  **Severity**.  Checked.
+  **Found**.  2026-11-10, by issue [#31]'s session, at Lean v4.33.1 and
   Agda 2.8.0.
+  **What was asked**.  Lean's kernel computes fifteen operations on
   numerals with an arbitrary-precision library (`reduce_nat`,
   [`type_checker.cpp`, lines 702 to 733][kernel-reduce-nat]), so a proof
   can rely on an operation's definition only where an argument is not a
   numeral.  The operation table of [#31] gives up four of those
   definitional equations in Agda (`Nat.sub`'s at a successor in the safe
   profiles, the fuel equations of `Nat.div.go` and `Nat.modCore.go`,
   `Nat.bitwise`'s at zero for an unknown `f`), and the safe profiles
   must replace each use by a cast.  Asked: whether the kernel's
   diagnostics, whose counters record each unfolding of a definition
   (`record_unfold`, line 571), find those uses, given that `whnf` tries
   the library first (line 765) but the lazy unfolding of a definitional
   equality tries it only when neither side has a free variable (lines
   1093 to 1099), so that an unfolding may also be one of a comparison
   of two open terms.
+  **The answer**.  The counters give an upper bound that was tight where
   Agda could test it.  Re-checking all 63,034 theorems and safe
   definitions of `Init` with the diagnostics on rejected none and named
   663 constants that unfold `Nat.sub`, 53 `Nat.div.go`, 4
   `Nat.modCore.go` and 167 `Nat.bitwise`, besides their own equation
   lemmas.  In `Init.Prelude` and `Init.Core` the constants that unfold
   `Nat.sub` are `Nat.sub_le` and `Nat.succ_sub_succ_eq_sub`, and Agda,
   with `Nat.sub` the builtin monus and no rewrite rule, refuses exactly
   those two in `ByteArray.IsValidUTF8`'s closure and in `Init.Core`'s
   whole closure, and nothing else there.  Of the
   four that unfold `Nat.modCore.go`, `Nat.modCoreGo_lt` is refused under
   the table, while `Nat.modCore_lt` checks: the counter names a use of
   the definition, not of the equation the table loses, which is the
   upper bound the question expected.  The counters do not name the
   equation used, and they cannot see what the library computes.
+  **To rerun**.  `docs/foundations/probes/lean/NatOpsUses.lean`, from
   `translator/`, 91 s; and the checker on a scaffold whose `Nat.sub`
   rules have their `REWRITE` pragma removed
   ([`foundations/nat-operations.md`][nat-operations], "`Nat.sub`: four
   candidates").
+  **Upstream**.  Nothing to report.

## LF-16: the kernel expands a string literal to Lean's own `toExpr` of its code points

+  **Severity**.  Checked.
+  **Found**.  2026-11-24, by issue [#88]'s session, at Lean v4.33.1.
+  **What was asked**.  Issue [#88] emits each string literal as the term
   Lean's kernel expands it to, so that Agda compares what the kernel
   compares.  Asked: what that term is at the pin, exactly, and whether
   expanding it can close a cycle, a literal inside the closure of the
   constants it names.
+  **The answer**.  `string_lit_to_constructor`
   ([`inductive.cpp`, lines 1368 to 1380][kernel-string-lit]) decodes the
   literal's UTF-8 into code points and builds `String.ofList` over
   `List.cons.{0} Char (Char.ofNat k)` for each code point `k`, a natural
   number literal, ending in `List.nil.{0} Char`; the kernel calls it
   where a recursor meets a literal (`inductive.h`, line 97), where a
   projection does (`type_checker.cpp`, line 422), and where a comparison
   meets one against an application of `String.ofList`, the constant of
   line 1342 (lines 1145 to 1156).  That is the term
   `mkApp (mkConst ``String.ofList) (toExpr s.toList)`, which
   `Lean.Meta.toCtorIfLit` builds before it reduces, for an escape, the
   empty string and a character of each UTF-8 length, one byte to four,
   and the kernel's `isDefEq` equates each with its literal
   (`translator/tests/Check.lean`, `checkLiterals`).  The closure of
   `String.ofList`, `Char.ofNat`, `List.cons` and `List.nil` has 373
   constants, 375 with `String.mk`, and none holds a string literal, so
   no expansion refers back to itself.
+  **To rerun**.  `lake test -- check` from `translator/`, which fails if
   either side moves with the pin; the cycle's count by the closure of
   those four constants.
+  **Upstream**.  Nothing to report.

## LF-17: `"a" = String.mk ['a']` by `rfl` rests, unseen, on proof irrelevance

+  **Severity**.  S2.
+  **Found**.  2026-11-24, by issue [#88]'s session, at Lean v4.33.1 and
   Agda 2.8.0.
+  **What happened**.  `String.ofList` and the deprecated `String.mk` have
   one body in the source, `⟨List.utf8Encode data, .intro data rfl⟩`
   (`Init/Prelude.lean`, line 3557; `Init/Data/String/Bootstrap.lean`,
   line 150), and `"a" = String.mk ['a']` holds by `rfl`.  As kernel
   terms the bodies differ: the elaborator abstracts each one's proof of
   validity into a theorem of its own, `String.ofList._proof_1` and
   `String.mk._proof_1`, with one statement and one proof, and the kernel
   identifies the two by definitional proof irrelevance.  A translator
   that keeps theorems opaque sees two different constants; the profile U
   scaffold checks the equation only after the checker's fallback unfolds
   both theorems (the golden tree `strings`).
+  **Meaning**.  A proof by `rfl` between two definitions written alike
   can rest on proof irrelevance without saying so, through the proofs
   the elaborator abstracts; the encoding of `Prop` ([#27]) decides what
   such a proof becomes in profiles K and CC.
+  **To rerun**.  `#print String.mk` and `#print String.ofList` with
   `set_option pp.proofs true`; the listing
   `tests/expected/scaffolds/strings/U/TranslatorTests/Input/Strings.checked.txt`.
+  **Upstream**.  Nothing to report: it is the elaborator's documented
   treatment of proofs inside definitions.

## LF-18: the kernel accepts every instance of a constant at zero and successor levels

+  **Severity**.  Checked.
+  **Found**.  2026-11-24, by the Prop-instantiation specialization
   ([#28]), at Lean v4.33.1.
+  **The question**.  The translator emits a universe-polymorphic constant
   as instances: the constant's type, value and recursor rules with `0`
   or `u + 1` substituted for each level parameter that matters, and
   every level rewritten to the translator's own normal form, a maximum
   of a constant and of parameters under successors
   ([`translator/levels.md`][levels]).  Lean's kernel checked the constant
   once, with its parameters free, and it decides the equality of two
   levels by a normal form that is not complete: `Level.normalize` leaves
   `imax u v` as it is.  So it is a question whether the kernel accepts
   each instance when it is checked again as a declaration of its own,
   which the sharing pass and the printer rely on when they hand instance
   terms to `Lean.Kernel.check` and `Lean.Kernel.whnf`.
+  **The answer**.  It does, for `Init`.  Every one of the 79,997
   instances of `Init`'s 65,994 constants (631 modules, every pattern of
   every constant) was checked: each axiom, safe definition, theorem and
   opaque constant added to the environment under a fresh name by
   `addDeclCore`, and the type and the recursor rules of each inductive
   type, constructor, recursor and quotient primitive typed by
   `Lean.Kernel.check`.  None was rejected, in 137 s.  The same run found
   no `imax` in any instance, every level in normal form, and every
   reference selecting an instance that was made.  The control is the
   other way of writing a nonzero parameter, as `u` under an assumption
   the kernel does not have: `f.{u} : Sort u → Sort (max 1 u)` for a
   function whose type is `Sort (imax 1 u)` is rejected, as it should be,
   since the two differ at `u = 0`.
+  **To rerun**.  From `translator/`:
   `LEVELS_MODULES="$(lake env lean scripts/ModuleList.lean | tr '\n' ' ')" lake test -- levels`,
   and without the variable for the closure of `Init.Core` alone (3,540
   instances, 3 s), which `make test` runs.  The control is
   `docs/translator/probes/L04NonzeroParameter.lean`.
+  **Upstream**.  Nothing to report.

## LF-19: `addDeclCore` reports success for a private name whose user name is taken, and drops the declaration

+  **Severity**.  S2.  Nothing reaches the kernel that should not; a
   program that adds a declaration is told it was added when it was not.
+  **Found**.  2026-11-26, while measuring the translator over all of
   `Init` for the review of [#95], at Lean v4.33.1.
+  **What**.  `Environment.addDeclCore` returns `Except Kernel.Exception
   Environment`.  A private name such as `_private.B.0.foo.1` has the
   user name `foo.1` (`privateToUserName`), and the environment keeps
   one constant per user name among the constants added to it
   ([`AsyncConsts.add`][async-consts-add]).  When a constant of that user
   name was added before (`_private.A.0.foo.1`), the second call prints
   `PANIC … duplicate normalized declaration name`, twice, and returns
   `.ok` with an environment in which `contains` and `find?` do not see
   the new constant.  A compiled program goes on after a `panic!`, so
   the missing constant shows only when something later looks it up.
   Imported constants are not checked this way: two modules' private
   constants of one user name, such as
   `_private.Init.Omega.IntList.0.List.getElem?_zipWith.match_1.eq_2` and
   `_private.Init.Data.List.Zip.0.List.getElem?_zipWith.match_1.eq_2`,
   coexist in `Init`; it is adding a declaration that trips it.
+  **Evidence**.  The probe below prints the panic and then `second
   returned ok: contains a true, contains b false, find? b false`.  In
   the translator, the sharing pass names an auxiliary `owner._share.k`
   (`auxiliaryName`) and `addAuxiliaries` adds it with `addDeclCore`, so
   the auxiliaries of two such private constants collide.  Over the 631
   modules of `Init` with `--out`, on `main` at 53fea3b, 11 pairs collide
   (22 panic lines), and the run stops with `unknown constant
   _private.Init.Omega.IntList.0.List.getElem?_zipWith.match_1.splitter._share.1`
   and exit 1, in 74 s; with `--specialize` the same pairs collide at
   each instance (42 panic lines) and the run stops the same way.  The
   golden trees of `make test` and `Init.Core`'s closure hold no such
   pair.
+  **To rerun**.  `lean --run` on the following, inside `nix develop
   .#lean`:

       import Lean
       open Lean

       def main : IO Unit := do
         initSearchPath (← findSysroot)
         let env ← importModules #[{ module := `Init }] {}
         let a : Name := .num (.str (.num (.str (.str .anonymous "_private") "A") 0) "foo") 1
         let b : Name := .num (.str (.num (.str (.str .anonymous "_private") "B") 0) "foo") 1
         let decl (n : Name) : Declaration := .defnDecl
           { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0,
             hints := .abbrev, safety := .safe, all := [n] }
         match env.addDeclCore 0 0 (decl a) none with
         | .error _ => IO.println "first rejected"
         | .ok env1 =>
           match env1.addDeclCore 0 0 (decl b) none with
           | .error _ => IO.println "second rejected with a kernel exception"
           | .ok env2 => IO.println s!"second returned ok: contains a {env2.contains a}, contains b {env2.contains b}, find? b {(env2.find? b).isSome}"

+  **Upstream**.  The panic is known from the elaborator's side
   ([lean4#8627], open: an invalid `structure` declaration prints it);
   that `addDeclCore` then returns `.ok` without the constant is not
   reported.
+  **For this project**.  An auxiliary's name must stay unique once its
   private prefix is dropped, and `addAuxiliaries` should check that each
   constant it adds is in the environment it gets back; a tree of all of
   `Init` cannot be emitted until then.

[#7]: https://github.com/formalverification/lean2agda/issues/7
[#8]: https://github.com/formalverification/lean2agda/issues/8
[#69]: https://github.com/formalverification/lean2agda/pull/69
[#70]: https://github.com/formalverification/lean2agda/pull/70
[#11]: https://github.com/formalverification/lean2agda/issues/11
[#26]: https://github.com/formalverification/lean2agda/issues/26
[#71]: https://github.com/formalverification/lean2agda/pull/71
[lean4#15226]: https://github.com/leanprover/lean4/issues/15226
[lean4#15385]: https://github.com/leanprover/lean4/pull/15385
[catalog-hatches]: https://github.com/formalverification/lean2agda/blob/main/docs/foundations/gap-catalog.md#trust-escape-hatches
[catalog-k]: https://github.com/formalverification/lean2agda/blob/main/docs/foundations/gap-catalog.md#k-and-uip
[report]: reports/atlas-mathlib-v4.33.1-0df444a.md
[atlas-readme]: ../atlas/README.md
[gcd-succ-notes]: ../corpus/nat-gcd-succ/notes.md
[lists-notes]: ../corpus/lists-subset-refl/notes.md
[#73]: https://github.com/formalverification/lean2agda/pull/73
[array-basic]: https://github.com/leanprover/lean4/blob/v4.33.1/src/Init/Data/Array/Basic.lean#L1475-L1490
[array-runtime]: https://github.com/leanprover/lean4/blob/v4.33.1/src/runtime/object.cpp#L2719-L2764
[flatten-benchmark]: ../translator/scripts/FlattenBenchmark.lean
[#16]: https://github.com/formalverification/lean2agda/issues/16
[name-printer]: https://github.com/leanprover/lean4/blob/v4.33.1/src/Init/Data/ToString/Name.lean
[name-probe]: ../translator/scripts/NamingAtlasProbe.lean
[#9]: https://github.com/formalverification/lean2agda/issues/9
[#39]: https://github.com/formalverification/lean2agda/issues/39
[finset-notes]: ../corpus/finset-card-image/notes.md
[#17]: https://github.com/formalverification/lean2agda/issues/17
[export-visited]: https://github.com/leanprover/lean4export/blob/v4.33.0/Export.lean#L38
[export-format]: https://github.com/leanprover/lean4export/blob/v4.33.0/format_ndjson.md
[expr-eqv]: https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Expr.lean#L804-L812
[#21]: https://github.com/formalverification/lean2agda/issues/21
[#25]: https://github.com/formalverification/lean2agda/issues/25
[#30]: https://github.com/formalverification/lean2agda/issues/30
[report-quot]: reports/quotient-rules-2026-11-08.md
[lake-toml-name]: https://github.com/leanprover/lean4/blob/v4.33.1/src/lake/Lake/Load/Toml.lean#L447
[lake-name]: https://github.com/leanprover/lean4/blob/v4.33.1/src/lake/Lake/Util/Name.lean#L24-L25
[lake-test-driver]: https://github.com/leanprover/lean4/blob/v4.33.1/src/lake/Lake/CLI/Actions.lean#L75-L87
[#31]: https://github.com/formalverification/lean2agda/issues/31
[kernel-reduce-nat]: https://github.com/leanprover/lean4/blob/v4.33.1/src/kernel/type_checker.cpp#L702-L733
[nat-operations]: foundations/nat-operations.md
[#88]: https://github.com/formalverification/lean2agda/issues/88
[kernel-string-lit]: https://github.com/leanprover/lean4/blob/v4.33.1/src/kernel/inductive.cpp#L1368-L1380
[#27]: https://github.com/formalverification/lean2agda/issues/27
[#28]: https://github.com/formalverification/lean2agda/issues/28
[levels]: translator/levels.md
[#95]: https://github.com/formalverification/lean2agda/pull/95
[lean4#8627]: https://github.com/leanprover/lean4/issues/8627
[async-consts-add]: https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Environment.lean#L459-L468
