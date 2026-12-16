<!-- File: docs/reports/lyphyser-comparison-2026-12-15.md -->

# The comparison with lyphyser/lean2agda, 2026-12-15

The measurements behind [`../related-work.md`][comparison], "lyphyser/lean2agda:
the comparison", for issue [#24]: lyphyser's tool and this project's translator
run on the same sixteen trees, the tool's failures traced to their causes, the
times of the trees both tools accept taken back to back, and three experiments
that the verdicts rest on.  The scripts are under
[`scripts/lyphyser/`][scripts]; the commands are at the end.  Every time is
wall seconds and every date UTC.

## What was run

+  **The tool**: lyphyser/lean2agda at `fbd86b6` (2024-09-13), its last commit,
   built by [`build.sh`][build] with its own toolchain, the official Lean
   v4.12.0-rc1 binary, and its own Batteries, `46fed98`.  The Mathlib it reads
   is `bb7a63b` (2024-09-13), the last commit of master before the tool's,
   whose toolchain is v4.12.0-rc1 and whose Batteries is the same `46fed98`;
   its 5,059 prebuilt files still came from Mathlib's cache, so nothing was
   built from source.  From an empty cache directory the script took 90 s.
+  **Our translator**: this repository at the branch's base, `d605103`
   (`main` after [#103]), which the comparison does not change, with Lean
   v4.33.1 and Mathlib at its pinned tag, run by `make goldens`: each tree's
   refusal loop, then its final state checked fresh.
+  **The trees**: the thirteen of `translator/tests/goldens.txt` and the three
   largest corpus closures ([#94]), each named at the tool's pin by its module
   there ([`trees.txt`][trees]).  A tree with no declaration is every constant
   its module owns.
+  **Agda**: 2.8.0 from the dev shell, each output checked cold, under the
   bounds the checker gives one module: GHC's heap at 8G and the clock at
   3,600 s.  Where a refusal might be an artifact of Agda's version (the tool
   predates Agda 2.8.0), the same file was checked under Agda 2.7.0.1 and
   2.6.4.3, the releases of 2024, from nixpkgs' `nixos-24.11` (`50ab793`) and
   `nixos-24.05` (`b134951`).
+  **The machine**: the laptop of [`../performance.md`][performance], a
   20-thread Intel Core i9-12900H with 62 GB, which other sessions shared.
   The tool's batch ran 05:12 to 05:36 at load averages of 2 to 11; our
   goldens 05:18 to 06:14, at about 5 rising to 30 while other sessions'
   jobs ran, and back to 1; the scale experiment and the paired times from
   15:01, at 0.1 to 5.5.  The paired times are
   the ones to compare; the others carry that noise.

## The same declarations

Each tool reads a declaration as its own pin elaborated it, twenty-one
releases apart, so a size or time is read against what each had to translate.
[`Closure.lean`][closure] counts a closure as the translator does
(`Core/Closure.lean`: types and values, an inductive's block, constructors and
recursors, a recursor's rules, the quotient package) with API present at both
pins, so the one file runs at both; at v4.33.1 it gives our goldens' own
counts.  For a module, its roots leave out the old code generator's auxiliary
constants (`_rarg`, `_closed_N`, `_spec_N`), which v4.12.0-rc1 keeps in the
environment and v4.33.1 does not: 544 of `Init.Core`'s 1,409 constants at rc1.

The core entries are close at both pins: `Nat.gcd_self` 328 and 334,
`Nat.gcd_succ` 295 and 271, `List.reverse_reverse` 38 and 41.  Mathlib's
closures moved more in two years: `Finset.card_image_of_injective` 1,264 and
3,367, `Lists'.Subset.refl` 160 and 219.  The `Init` fragments grew (the
second column below); `Init.Data.Nat.Gcd` owns 73 constants at rc1 and 135
now.

## The tool, tree by tree

From `run.sh`'s `summary.tsv`.  *Tool* is how its run ended: done, or the
constant it stopped on; *Declarations* counts the declarations of its one
file, which are *Instances* (one per level pattern of a Lean constant) and
*Shared* (the deduplication pass's constants, `#N`); *Postulates* counts the
file's postulates.  A run that stopped leaves a partial file, which is not a
translation and whose Agda result is not counted.

| Tree | Roots | Closure, rc1 | Closure, v4.33.1 | Tool | Tool s | Tool MiB | Bytes | Lines | Declarations | Instances | Shared | Postulates | Agda 2.8.0 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `list-reverse-reverse` | 1 | 38 | 41 | done | 0.04 | 101 | 13,658 | 333 | 30 | 28 | 2 | 1 | checks, 0.16 s, 62 MiB |
| `nat-gcd-self` | 1 | 328 | 334 | done | 0.24 | 95 | 320,135 | 6,998 | 520 | 307 | 213 | 4 | checks, 3.62 s, 478 MiB |
| `nat-gcd-succ` | 1 | 295 | 271 | done | 0.21 | 94 | 297,360 | 6,345 | 457 | 276 | 181 | 4 | checks, 2.97 s, 402 MiB |
| `lists-subset-refl` | 1 | 160 | 219 | `List.Mem.rec`: levels | 0.38 | 851 | 37,077 | 894 | 85 | 67 | 18 | 1 | partial file |
| `multiset-map-map` | 1 | 87 | 110 | `List.Perm.rec`: levels | 0.37 | 849 | 7,115 | 181 | 19 | 19 | 0 | 1 | partial file |
| `set-ext` | 1 | 26 | 26 | done | 0.10 | 306 | 6,974 | 181 | 21 | 20 | 1 | 5 | `ParseError`, then `ClashingDefinition` |
| `order-hom-map-lfp` | 1 | 614 | 596 | `Exists.rec`: levels | 0.52 | 859 | 294,479 | 7,724 | 509 | 372 | 137 | 5 | partial file |
| `subtype-coe-eta` | 1 | 21 | 20 | done | 0.24 | 625 | 41,027 | 811 | 34 | 31 | 3 | 0 | checks, 0.29 s, 79 MiB |
| `substructure-closure-le` | 1 | 1,537 | 1,879 | `Exists.rec`: levels | 0.74 | 1,064 | 301,787 | 7,918 | 522 | 385 | 137 | 5 | partial file |
| `init-prelude` | 1,687 | 1,687 | 2,309 | stopped by hand at 1,250 s | 1,250.16 | 6,059 | 118,784 | 3,001 | 299 | 214 | 85 | 0 | partial file |
| `init-core` | 865 | 1,547 | 2,140 | `Exists.rec`: levels | 0.26 | 70 | 155,409 | 3,730 | 289 | 263 | 26 | 1 | partial file |
| `init-data-nat-basic` | 453 | 801 | 916 | `Exists.rec`: levels | 0.18 | 71 | 67,040 | 1,871 | 211 | 125 | 86 | 1 | partial file |
| `init-data-nat-gcd` | 73 | 596 | 808 | `Exists.rec`: levels | 0.45 | 94 | 322,890 | 7,032 | 529 | 319 | 210 | 4 | partial file |
| `finset-card-image` | 1 | 1,264 | 3,367 | `List.Perm.rec`: levels | 1.19 | 872 | 7,523 | 197 | 23 | 23 | 0 | 1 | partial file |
| `subgroup-card-dvd` | 1 | 5,790 | 6,918 | `Nonempty.rec`: levels | 2.52 | 1,051 | 247,762 | 6,202 | 287 | 252 | 35 | 5 | partial file |
| `real-sqrt-nonneg` | 1 | 10,055 | 11,036 | `Exists.rec`: levels | 110.84 | 1,280 | 487,806 | 11,654 | 710 | 486 | 224 | 4 | partial file |

`init-prelude` ran before `Closure.lean` stopped leaving out `_override`
constants as auxiliaries: its 1,687 roots lack the five unsafe
`Lean.Name.*._override` constants that the committed script adds (1,692).  The
run's outcome does not depend on them; the next section says why.

The tool's shipped example, `examples/Nat.gcd_self.agda`, is not what its last
commit prints: it has 6,942 lines and the run above 6,998, since the commits
after the example (`36be207`, "Adjust constant in generated levels") changed
the printed levels, `Set u` becoming `Set (lone ⊔ u)`.  A second build from an
empty cache printed the 6,998 lines byte for byte.

## Why the tool stops

+  **"incorrect number of levels in const usage expression: 0 instead of 1"**,
   ten trees.  Translating a recursor, the tool takes the constructor's
   universe levels to be the recursor's less the first `numMotives`
   (`Lean2Agda/Main/Translate.lean`, line 252).  A recursor has one motive
   level when its type eliminates into every sort and none when it eliminates
   only into `Prop`, so for `Exists.rec`, `Nonempty.rec`, `List.Mem.rec` and
   `List.Perm.rec` the constructor loses its level, and so do the nested
   recursors `Lean.Syntax.rec_1` and `rec_2`, whose `numMotives` is three.
   The tool stopped at `Exists.rec` on six trees, at `List.Perm.rec` on two,
   and at `List.Mem.rec` and `Nonempty.rec` on one each; the four trees it
   finishes need none of these recursors.
+  **`_unsafe_rec` companions**, `init-prelude`.  Its run grew to 6,059 MiB in
   1,250 s, writing nothing after its first 118,784 bytes, and was stopped.
   Run alone under a 20 s bound, each of `Init.Prelude`'s 32 `_unsafe_rec`
   constants (the unsafe, self-referential companions of recursive
   definitions, `Nat.add._unsafe_rec` among them) ran into the bound, and no
   other root of the chunks below that ran into theirs.  Our scaffold
   postulates the same 32 as cycles
   ([`../translator/printing.md`][printing-scaffold]).
+  **Computed fields**: `Lean.Name._impl.casesOn` and `Lean.Name._impl.rec`
   stop with "unexpected local name Lean.Name.anonymous._impl".

Run on chunks of 50 of `Init.Prelude`'s roots, a minute each, nine chunks ran
into the bound and five stopped on one of the errors above; then each root of
the nine chunks was run alone.

## Why Agda refuses `set-ext`

The tool finishes `Set.ext`, and Agda refuses its file on two printer
defects, under 2.8.0, 2.7.0.1 and 2.6.4.3 alike, so neither is an artifact of
Agda's version:

+  **A `let` of more than one line**.  `funext`'s proof holds two `let`s, which
   the tool prints with each further binding on a line that begins `; `, left
   of the layout block the `let` opened, and Agda stops with
   `Expected sequence of possibly hidden bound identifiers`.  Every `let` the
   tool prints has that shape.  A minimal test under Agda 2.8.0: aligned
   bindings without `;` check, a `;` line left of the block fails the same
   way, and explicit braces with a type signature fail too.
+  **`Set`**.  With the two `let`s realigned by hand (the bindings moved to the
   block's column, the continuation lines indented past it), the file parses,
   and Agda stops at Mathlib's `Set`, which the tool prints as `Set`, with
   `Multiple definitions of Set`: the header opens `Agda.Primitive`, which
   exports Agda's own (`Lean2Agda/Aux/Ident.lean`: "TODO: handle identifiers
   conflicting with Agda defs").

Past those two, `funext`'s proof needs `Quot.lift` to compute on `Quot.mk`,
and the tool postulates `Quot.lift` with no computation rule; that third
refusal was not reached.

## Our side

From `make goldens RESULTS=…` at `d605103`; every golden matched its
committed listings.  The counts are those of [`../performance.md`][performance]
as amended by its "Since the baseline"; the times carry the load above.

| Tree | Modules | MB | Values | Checked | Refused | Final s | Final MiB | Loop s |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `list-reverse-reverse` | 6 | 0.02 | 21 | 21 | 0 | 0.3 | 54 | 1 |
| `nat-gcd-self` | 8 | 0.62 | 266 | 260 | 6 (#26 1, #27 2, #31 3) | 4.4 | 226 | 91 |
| `nat-gcd-succ` | 7 | 0.31 | 201 | 199 | 2 (#26 1, #31 1) | 3.0 | 236 | 15 |
| `lists-subset-refl` | 9 | 0.17 | 141 | 136 | 5 (#26 4, #89 1) | 1.7 | 95 | 17 |
| `multiset-map-map` | 10 | 0.12 | 66 | 65 | 1 (#26 1) | 1.3 | 89 | 3 |
| `set-ext` | 4 | 0.01 | 11 | 11 | 0 | 0.2 | 52 | 0 |
| `order-hom-map-lfp` | 25 | 0.50 | 398 | 387 | 11 (#26 1, #27 2, #31 1, #89 7) | 5.7 | 307 | 49 |
| `subtype-coe-eta` | 4 | 0.02 | 11 | 9 | 2 (#26 1, #27 1) | 0.2 | 54 | 0 |
| `substructure-closure-le` | 81 | 4.93 | 1,533 | 1,477 | 56 (#26 1, #27 13, #31 3, #89 39) | 48.1 | 591 | 1,368 |
| `init-prelude` | 4 | 1.29 | 1,902 | 1,897 | 5 (#26 1, #27 3, #31 1) | 84.6 | 1,624 | 1,142 |
| `init-core` | 7 | 1.59 | 1,768 | 1,746 | 18 (#26 2, #27 15, #31 1), 4 behind a refused type | 21.1 | 1,320 | 792 |
| `init-data-nat-basic` | 10 | 2.18 | 810 | 805 | 5 (#26 1, #27 1, #31 1, #89 2) | 13.8 | 590 | 47 |
| `init-data-nat-gcd` | 9 | 3.31 | 696 | 688 | 8 (#26 1, #27 2, #31 5) | 16.4 | 533 | 237 |

The three largest closures were not run again: their loops stop under the
checker's bounds, as [`../performance.md`][performance] reports, and [#94]
takes them.  `init-prelude`'s loop took 1,142 s here against 327 s at the
baseline's load of 1 to 5; the counts did not move.

## The trees both tools accept

Four trees: lyphyser's file checks whole, and our tree passes.

**What each postulates**.

+  lyphyser: `List.reverse_reverse`, `propext`; `Nat.gcd_self` and
   `Nat.gcd_succ`, `propext`, `Acc:rec#zn`, `Acc:rec#nn` and
   `WellFounded:fixFEq#nn`; `Subtype.coe_eta`, nothing.  Every value of its
   closure is a definition.
+  Ours: the axioms and quotient primitives of each closure (at v4.33.1 the
   gcd closures hold the quotient package, with `Quot.lift` and `Quot.ind`
   computing through rewrite rules, and `Quot.sound`), and the values the
   loop refused: 0, 6, 2 and 2, each classified to the issue whose work
   removes it.

**Under `Prop`**.  The difference is the encoding of propositions: the tool
prints `Prop` with an instance per level pattern, where profile U prints
`Set`.  Our translator's `--specialize --prop`, the measurement switch of
[#28], emitted and looped on the same four trees refuses 0, 3, 1 and 0
values, every one of them [#31]'s fuel equations (`Nat.modCoreGo_lt`,
`Nat.modCore.go.eq_1` and `Nat.modCore.go.fuel_cong`; the tool's rc1 has no
fuel, and it postulates `WellFounded.fixFEq` instead), against 0, 6, 2 and 2
under profile U.

**Times, paired**.  [`paired.sh`][paired] checked each file and tree cold,
three rounds, back to back, at load averages of 1.4 to 5.5: lyphyser's file,
then our tree with `agda_check.py --fresh` at `-j 1` and at `-j 4`.  The
script then bounded lyphyser's run by the heap alone; every run ended in
under 7 s, so the clock of 3,600 s that the pull request's review added to
both sides changes none of them.  The medians of the three rounds:

| Tree | lyphyser s | lyphyser MiB | Ours `-j 1` s | Ours `-j 4` s | Ours largest MiB |
| --- | --- | --- | --- | --- | --- |
| `list-reverse-reverse` | 0.19 | 64 | 0.41 | 0.37 | 53 |
| `nat-gcd-self` | 3.87 | 332 | 6.04 | 5.13 | 226 |
| `nat-gcd-succ` | 3.52 | 367 | 3.60 | 3.54 | 236 |
| `subtype-coe-eta` | 0.33 | 84 | 0.28 | 0.28 | 54 |

lyphyser's file was the faster in every round for `list-reverse-reverse`
and `nat-gcd-self`; for the other two the tools traded places from round to
round.  Our tree is 1.9 times lyphyser's file in bytes for
`nat-gcd-self` (618,484 against 320,135) and 1.05 times for `nat-gcd-succ`
(312,263 against 297,360); its largest Agda process is a module's, at about
two thirds of the tool's one file for both.

## Three experiments

**Lambda binder types**.  The tool's switch `--erase-lambda-types` prints
`λ x → b` without the binder's type.  Its outputs with the switch, checked
under Agda 2.8.0 once each:

| Tree | Bytes | With the switch | Saved | Agda |
| --- | --- | --- | --- | --- |
| `list-reverse-reverse` | 13,658 | 12,056 | 12 % | checks |
| `nat-gcd-self` | 320,135 | 200,842 | 37 % | checks |
| `nat-gcd-succ` | 297,360 | 180,355 | 39 % | checks |
| `subtype-coe-eta` | 41,027 | 28,099 | 32 % | checks |

Its other switch, `--omit-implicits`, is parsed and never read at `fbd86b6`:
the output is byte for byte the default's.

**`Acc.rec`**.  The tool postulates every instance of `Acc.rec` by name
(`Translate.lean`, line 246), under the note
`-- TODO: && levelKinds[0]? == some (.pos)`, which would postulate only the
instance whose motive is not a proposition.  The probes
[`AccRecProp.agda`][probe-prop] and [`AccRecSet.agda`][probe-set] take the
tool's own `Acc` and define each instance by pattern matching: Agda 2.8.0
accepts `Acc:rec#zn` and refuses `Acc:rec#nn` with `SplitInProp` ("Cannot
split on datatype in Prop unless target is in Prop").  The note is right,
and the code postulates one recursor more than Agda needs.

**One file at scale**.  The README says that on larger tasks Agda runs out of
memory on the one file.  No tree of the comparison reached Agda at size, since
the tool stops first, so the largest file it can make was built by hand: of
the 1,355 roots of `Init.Data.Nat.Basic`, `Init.Data.Nat.Gcd` and
`Init.Data.List.Lemmas` (less their `_unsafe_rec` companions), 940 translate
alone under a 20 s bound, and 848 of those print no `let`.  The 848 together
translate in 2.5 s into one file of 4,259,626 bytes and 86,835 lines.  Agda
checked 933 of its declarations in 45 s, with a peak of 2,134 MiB, and
refused two: `Exists#n`, a record in `Prop` with a field in `Set`
(`ConstructorDoesNotFitInData`), and `Bind:bind` (`UnequalTerms`).  So
Agda's refusals come before its memory does; the 940 roots with their `let`s
make a file of 5,775,777 bytes that stops at its first `let`.

## The commands

From the repository's root, on x86_64-linux (the scripts refuse any other
system), outside the dev shell for the first:

```sh
scripts/lyphyser/build.sh            # the tool, and Mathlib bb7a63b's cache
nix develop .#agda --command scripts/lyphyser/run.sh OUT/lyp
nix develop --command make goldens RESULTS=OUT/ours
nix develop .#agda --command scripts/lyphyser/paired.sh OUT/lyp OUT/ours 3 \
    list-reverse-reverse nat-gcd-self nat-gcd-succ subtype-coe-eta
```

`run.sh` writes each tree's file, counts and Agda output under `OUT/lyp`, and
the table above as `OUT/lyp/summary.tsv`; `paired.sh` writes
`OUT/lyp/paired.tsv`.  The closures at our pin are `Closure.lean` run from
`translator/` under `nix develop .#lean`:

```sh
lake env lean --run ../scripts/lyphyser/Closure.lean Init.Data.Nat.Gcd : Nat.gcd_self
```

The probes check with `agda` inside `nix develop .#agda`.  The experiments
that the scripts do not run were these, at the tool's pin (`L` the `bin`
directory `nix build ./scripts/lyphyser --print-out-paths` gives, `T` the
tool's checkout under the cache directory):

```sh
# the switch, one tree
cd "$T" && PATH="$L:$PATH" lake env .lake/build/bin/lean2agda \
    --erase-lambda-types Init.Data.Nat.Gcd -- Nat.gcd_self > Out.agda
# one root, as the Init.Prelude search ran each
PATH="$L:$PATH" timeout 20 lake env .lake/build/bin/lean2agda \
    Init.Prelude -- Nat.add._unsafe_rec > /dev/null
```

and for one file at scale, the same command with every root that passed
alone and printed no `let`, then `agda +RTS -M8G -RTS -v tc.decl:5 Out.agda`.

[#24]: https://github.com/formalverification/lean2agda/issues/24
[#26]: https://github.com/formalverification/lean2agda/issues/26
[#27]: https://github.com/formalverification/lean2agda/issues/27
[#28]: https://github.com/formalverification/lean2agda/issues/28
[#31]: https://github.com/formalverification/lean2agda/issues/31
[#89]: https://github.com/formalverification/lean2agda/issues/89
[#94]: https://github.com/formalverification/lean2agda/issues/94
[#103]: https://github.com/formalverification/lean2agda/pull/103
[comparison]: ../related-work.md#lyphyserlean2agda-the-comparison
[performance]: ../performance.md
[printing-scaffold]: ../translator/printing.md#the-scaffold
[scripts]: ../../scripts/lyphyser/
[build]: ../../scripts/lyphyser/build.sh
[trees]: ../../scripts/lyphyser/trees.txt
[closure]: ../../scripts/lyphyser/Closure.lean
[paired]: ../../scripts/lyphyser/paired.sh
[probe-prop]: ../../scripts/lyphyser/probes/AccRecProp.agda
[probe-set]: ../../scripts/lyphyser/probes/AccRecSet.agda
