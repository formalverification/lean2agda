<!-- File: translator/README.md -->

# translator

The Lean 4 package that reads the elaborated Lean environment and emits
Agda.  Issue M1-3 created it as a Lake package, `lean2agda`, that
requires Mathlib and lean4export at pinned tags; issue M1-11 added the
axiom atlas; issue M2-1 added the translator's command line, the
environment loader and the golden-test harness; issue M2-2 added structured
name encoding, module paths, and reverse-map sidecars; issue M2-3 added the
expression printer, the sharing pass, and the profile U scaffold
(`../docs/translator/printing.md`); issue M2-4 added the inductive types,
as records and data types (`../docs/translator/inductives.md`); and issue
M2-6 gave the scaffold its rules for definitions, theorems, opaque
constants and axioms, its refusals, and the fallback that unfolds a
theorem a dependent needs; issue M2-11 wrote down its standards, as the
module map, `lake test`, and the version.  The architecture it implements
is described in the Description section of `../docs/GITHUB_PROJECT.md`
and in `../docs/architecture.md`, the companion note of ADR 0001
(`../docs/adr/0001-translation-architecture.md`); which file does what, in
what order and on what data is in [`architecture.md`], the module map,
which a test keeps true of this directory.

## Layout

+  `lakefile.toml`: the package, its libraries `Lean2Agda` and `Atlas`,
   the executables `lean2agda` and `atlas`, the test driver `unittests`
   with the fixtures and checks it builds, and its two requirements,
   Mathlib (tag v4.33.1) and lean4export (tag v4.33.0).
+  `VERSION`: the translator's version, which `lean2agda --version`
   prints ([`architecture.md`], "The version").
+  `lake-manifest.json`: the commit each requirement resolved to,
   Mathlib's own dependencies included; committed, never edited by hand.
+  `lean-toolchain`: a symlink to `../lean-toolchain`, so that the flake,
   `elan` and Mathlib's cache tool read one pin.
+  `Lean2Agda.lean`: the translator library's root module.
+  `Lean2Agda/Core/`: pure declaration types, command-line parsing,
   dependency closure and ordering, diagnostic rendering, statistics,
   name encoding, module paths, reverse maps, the expression printer
   (`Print.lean`), the sharing pass (`Share.lean`), the inductive types'
   shapes (`InductiveShape.lean`) and declarations (`Inductive.lean`), the
   scaffold's declarations (`Scaffold.lean`), and its tree of modules
   (`Modules.lean`).
+  `Main.lean`: the executable's root, `main`, which parses the command
   line and prints the usage or the version or runs the shell.
+  `Lean2Agda/Main.lean`: the IO shell, which loads compiled modules and
   writes the closure listing, the reverse-map sidecars, and the scaffold.
+  `tests/`: compiled Lean inputs, the unit checks `lake test` runs
   (`UnitTests.lean`, the driver, and `Check.lean`, `Inductives.lean`,
   `Modules.lean`, `Naming.lean`, `Printing.lean` and `Scaffold.lean`),
   atlas and golden fixtures, golden scaffold trees
   (`expected/scaffolds/<name>/`), and the shell
   harness.
+  `Atlas/`: the axiom atlas (`../atlas/README.md`).  `Record.lean`
   and `Graph.lean` are the pure core (the record and its line, the
   dependency graph and the exact axiom sets), `AutoDecl.lean` is
   Batteries' test for auto-generated declarations, `Collect.lean`
   reads a constant's record from an environment, and `Main.lean` is
   the executable: it imports Mathlib when it runs, so the library
   imports Lean only and building it never needs Mathlib's modules.
+  `scripts/Smoke.lean`: a standalone check that Mathlib's `.olean`
   files load.
+  `scripts/InductiveTypes.lean`: the inductive types of a module's
   closure or of a set of modules, one name per line, as roots for a
   scaffold that declares them all.

What each pin is and how to move it is in `../docs/pinning.md`.

## Using it

Every command runs inside the Nix shell (`nix develop`, or
`nix develop --command ...`) and, for `lake`, from this directory.  A
fresh checkout needs the following, once:

```sh
lake update --keep-toolchain   # clone Mathlib and lean4export into .lake/packages/
lake exe cache get             # fetch Mathlib's prebuilt .olean files
lake build                     # build the libraries and executables
```

`lake update` is the only command that populates `.lake/packages/` the
first time; `lake build` without it stops with "missing manifest".
Always pass `--keep-toolchain`, or Lake may rewrite the repository's
`lean-toolchain` through the symlink (`../docs/pinning.md` says what
happens then).  Mathlib's post-update hook runs `lake exe cache get`
itself, so the second command finds nothing left to fetch unless the
first was interrupted; it resumes an interrupted fetch.  Never build
Mathlib from source: if the cache tool reports files missing for the
pinned tag, stop and say so.

The `.olean` files land under `.lake/packages/*/.lake/build/`
(gitignored, several gigabytes); the compressed downloads stay in
`~/.cache/mathlib/`, shared by every checkout on the machine.  The cache
tool downloads with the shell's `curl`.

From the repository root the same steps are `make lean-cache`,
`make lean-build` and `make lean-smoke`.  The last checks the cache:
`lake build --no-build Mathlib` compiles nothing and fails (status 3)
if Lake finds any Mathlib module out of date, and
`lake env lean scripts/Smoke.lean` then prints the axioms of one Mathlib
theorem and one core theorem.  The exporter runs as follows:

```sh
lake exe lean4export Mathlib.Data.Finset.Card -- Finset.card_image_of_injective > out.ndjson
```

The translator's command line is as follows:

```sh
lake exe lean2agda --profile U --out out Init.Data.Nat.Gcd -- Nat.gcd_self
lake exe lean2agda --stats Init.Data.Nat.Gcd -- Nat.gcd_self
lake exe lean2agda --specialize --stats Init.Core
lake exe lean2agda --version
```

It prints an ordered closure of Lean declarations.  `--out DIR` also
writes the listing to `DIR/closure.txt`, a `.names.ndjson` sidecar per
source module under the supplied `--root NAME` (default `U`), and the
profile U scaffold, a tree of Agda modules, one per source module,
declaring the closure's constants with their printed types and values
(definitions transparent, theorems and opaque constants in `opaque`
blocks, the rest postulated), with `DIR/U.agda-lib`, `DIR/libraries` and
`DIR/U/Everything.agda`, beside `DIR/refusals.txt`, which names the
declarations the scaffold refuses (`sorryAx`, `unsafe`, and their
dependents) with the reason; `--share N` sets the sharing pass's
threshold, `--split BYTES` the size past which a module is cut into
parts (1 MB by default), and `--arithmetic agda|lean` whether the
recursive cores of the operations Lean's kernel accelerates on `Nat` are
the operation table's Agda definitions (`agda`, the default) or Lean's
compiled ones ([`../docs/foundations/nat-operations.md`]).  `--specialize`
emits, in place of each universe-polymorphic constant, its instances, one
per pattern of its split level parameters at zero (`Eq#z`, `Eq#n`), made
from the roots and what they use, with no `imax` left in any; with
`--stats` it appends the counts of instances.  `--prop`, a measurement,
prints a sort at level zero as `Prop` ([`levels.md`]).  A `DIR` holding a
module the run does not write is refused.  The naming API and sidecar schema are in [`naming.md`], the
printer, the sharing pass and the scaffold's declarations in
[`printing.md`], and the tree of modules, its split rule and the tree
checker `scripts/python/agda_check.py` in [`modules.md`].  `--stats` appends
counts to standard output.  Omit declarations after `--` to select all
declarations owned by the named modules.  Only profile U is available.
The closure API, dependencies, cycle handling, and output format are in
[`loading.md`].

`--version` prints `lean2agda` and the version in `VERSION`, read when
the executable is built.

`lake test`, here, builds and runs the unit checks: the executable
`unittests` (root `tests/UnitTests.lean`) runs `Check.lean`,
`Inductives.lean`, `Modules.lean`, `Naming.lean`, `Printing.lean` and
`Scaffold.lean` in turn, each against environments it imports when it runs, and exits 1 if
any fails.  Every check runs at every invocation; `lake test -- printing
naming` runs the named ones.  Run it from this directory, where the checks
find their fixtures.  `make test-unit` runs it from the repository root.

Run `make test-translator` from the repository root, or
`bash tests/run.sh` here.  It builds core Lean fixtures, runs `lake test`,
and diffs the golden outputs, including `Nat.gcd_self`, the names owned by
`Init.Data.Nat.Gcd`, and the scaffold trees with their listings.  It
also checks reverse maps and generated lexical fixtures with Agda, and
that `--version` prints `VERSION`.  It needs no Mathlib cache; Lake still
clones the source dependencies named in the manifest on a fresh checkout.
Its checks come in named parts, each assigned to a shard and each printing
its time when it passes; `make test-translator SHARD=K/N` runs shard K's
parts alone, as each job of the CI lane does.
`make test` includes both this harness and the Python suite;
`make test-python` runs the Python suite alone, which also checks the
module map against this directory.

The atlas runs as `lake exe atlas` (or `make atlas` from the root,
which also writes its report); `lake exe atlas --import MODULE --out
FILE` writes the records of a smaller environment.

`make test-naming-atlas ATLAS=atlas/mathlib-v4.33.1-0df444a.ndjson`, from
the repository root, checks injectivity over the atlas without loading
Mathlib.  The optional `lake exe naming-atlas-probe` compares the atlas
decoder with the original structured names in the pinned environment;
it needs the prebuilt Mathlib cache.

## Conventions

Conventions for everything that lands here are as follows:

+  a pure translation core with IO at the edges;
+  a `File:` header comment in every file;
+  small named definitions over large ones;
+  a golden test for every translation feature, under `tests/`.

[`architecture.md`]: ../docs/translator/architecture.md
[`loading.md`]: ../docs/translator/loading.md
[`naming.md`]: ../docs/translator/naming.md
[`modules.md`]: ../docs/translator/modules.md
[`levels.md`]: ../docs/translator/levels.md
[`printing.md`]: ../docs/translator/printing.md
[`../docs/foundations/nat-operations.md`]: ../docs/foundations/nat-operations.md
