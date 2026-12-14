<!-- File: CLAUDE.md -->

# CLAUDE.md: lean2agda

Guidance for Claude Code working in this repository.  lean2agda is a
Lean 4 to Agda translator and the Agda libraries it produces: a
translator written in Lean over the elaborated Lean environment, a
corpus of Mathlib declarations translated by hand that the translator
must reproduce, an atlas of what every Mathlib declaration depends on,
and the documentation of what Lean's type theory has that Agda's does
not.  The roadmap is `docs/GITHUB_PROJECT.md`; read its Description
section before changing anything structural.

## Build, check, and test

+  Enter the toolchain with `nix develop`; `flake.lock` pins Agda 2.8.0
   with agda-stdlib 2.3 and cubical 0.9, the Lean toolchain named in
   `lean-toolchain`, Python 3, `gh`, and the github-project engine.
   Never assume a system Agda or Lean.  `nix develop .#agda` leaves out
   Lean and `nix develop .#lean` leaves out Agda; both keep make, git and
   Python, but only the default shell carries `gh`, jq and the engine, so
   run the roadmap targets (`make lint`, `make update`) there.
+  `make doctor`, run in the default shell, prints the tool versions and
   fails, naming what is missing, unless `lean`, `lake`, `agda`,
   `python3`, `gh`, `jq`, the github-project engine, the standard
   library, and the cubical library all resolve, and unless
   `translator/lean-toolchain` agrees with `lean-toolchain`.  CI runs it on every
   pull request, in the `nix` job of `.github/workflows/ci.yml`, with
   `nix develop --ignore-environment --keep HOME` so that the runner's
   own python3, gh, jq and git cannot stand in for the shell's.  The
   job is a matrix whose jobs run side by side, each entering the same
   shell (M2-17): one runs `make doctor corpus-check test-python`, and
   one per shard runs `make test-translator SHARD=K/N`.  A later check
   joins a job's command or a part of `translator/tests/run.sh`, not a
   job of its own.
+  Type-check one Agda file inside the shell with `agda path/File.agda`;
   the shell's `agda` is a wrapper that passes the project-local
   `--library-file`, so a bare system `agda` would see no libraries.
+  `make help` lists every target.  `make corpus-check` type-checks every
   translated corpus entry under the flags its files declare
   (`corpus/README.md`); `make check` runs it, and with `OUT=DIR` also
   `make check-output`, which checks the tree `lake exe lean2agda --out
   DIR` emitted, module by module (`docs/translator/modules.md`).
   `make test` runs the Python suite under `scripts/python/tests/` and
   the translator's semantic and golden tests under `translator/tests/`;
   `make test-python` and `make test-translator` run them separately.
   `run.sh` comes in named parts, each assigned to one of its shards
   and each printing its time; `SHARD=K/N` runs shard K's parts alone,
   as each CI job does, and the Python suite checks that the workflow
   names every shard once.  The translator's harness,
   `translator/tests/run.sh`, runs `lake test` (`make test-unit`), which
   builds and runs the executable `unittests` over the Lean unit checks
   (`translator/tests/UnitTests.lean` names them), every check at every
   run, from `translator/` only; the checks that need Agda, a run's
   output or a golden file stay in `run.sh`.
   `make atlas` writes the axiom atlas of the pinned Mathlib and its
   report (`atlas/README.md`); it needs Mathlib's cache and about
   7.5 GiB of memory, and no CI job runs it.
+  `make goldens` translates every tree of `translator/tests/goldens.txt`
   (nine of the twelve corpus entries and the four `Init` fragments;
   the three largest Mathlib closures wait on M2-15), runs the refusal
   loop over it, checks its final state fresh, compares it with
   its golden under `translator/tests/expected/scaffolds/`, and prints
   the tables of `docs/performance.md`, failing unless every refusal is
   classified to an issue by `translator/tests/refusal-classes.txt`;
   `make goldens-update` rewrites the goldens of the trees whose checks
   succeed, and `GOLDENS=NAME...` picks some.  It needs Mathlib's cache
   and takes about 50 minutes on a 4-processor runner at `-j 2`, so the
   `goldens` workflow runs it nightly and on demand, not the
   pull-request job.  A new refusal in a golden needs its line in the
   classes file, naming the issue whose work removes it.
+  `docs/translator/architecture.md` is the translator's module map: a
   row for every tracked `.lean` and `.sh` file under `translator/` and
   for the Python the harness runs, with its stage and effects, the pass
   order and the data types.  The Python suite fails when a file lacks
   its row, a row names a missing file, a pure row's code uses `IO`, the
   pass order names a definition its file lacks, or a tracked `.lean`,
   `.py` or `.sh` file lacks a `File:` header naming its own path
   (`scripts/python/standards_check.py`).  A pull request that adds a
   module adds its row.
+  `translator/VERSION` is the translator's version, below `1.0.0` until
   the first generated library; `lean2agda --version` prints it, and
   `CHANGELOG.md` at the root has an entry per version listing its pull
   requests, newest first.  A pull request that changes the translator
   adds its line to the newest entry; the version moves only when a
   generated library must tell two translators apart (the map's "The
   version"), and the suite checks that the file and the changelog
   agree.  The version is never written into emitted files.
+  `translator/` is a Lake package requiring Mathlib and lean4export at
   pinned tags (`docs/pinning.md`).  Mathlib's prebuilt `.olean` files
   come from `lake exe cache get` there (`make lean-cache`); never
   rebuild Mathlib from source, and if the cache lacks files for the
   pinned tag, stop and say so.  Run every `lake update` as
   `lake update --keep-toolchain`: without the flag Lake may rewrite
   `lean-toolchain` through the `translator/lean-toolchain` symlink,
   and a Lean that lean4-nix lacks breaks every shell.  `make lean-build`
   and `make lean-smoke` build the package and check that Mathlib loads;
   no CI job runs the cache or Mathlib smoke check, since the cache is
   several gigabytes.  The translator harness builds its own targets in
   CI using core Lean only.
+  Do not commit generated artifacts: `*.agdai`, `.agda/`, `.lake/`,
   `result`, and anything the translator emits.  Generated libraries
   live in their own repositories (see the roadmap's Description).

## The roadmap file

`docs/GITHUB_PROJECT.md` is the single source of truth for project
STRUCTURE (milestones, labels, issue definitions, prose, dependency
graphs); GitHub owns STATE (issue numbers, open or closed, assignees).
Two commands move information between them, as follows:

+  `make populate` (file to GitHub) creates labels, milestones and
   issues and writes each new issue number back into the file.  It is
   idempotent.
+  `make update` (GitHub to file) rewrites only the regions between
   `<!-- BEGIN GENERATED -->` and `<!-- END GENERATED -->` markers;
   prose outside them is preserved byte for byte.

Edit prose in the file; edit the body of an already-created issue on
GitHub; never strip the `[MN-k]` prefix from an issue title on GitHub.
`make lint` checks the file's structure without network and must pass
before any pull request.  The committed skills `project-setup` and
`roadmap-upkeep` under `.claude/skills/` cover both workflows.

## Repository architecture

+  `translator/`: the Lean 4 package (a Lake project) that reads the
   elaborated environment and emits Agda; pure translation core
   (`Lean2Agda/Core/`), IO at the edges (`Main.lean`, the executable's
   root, and `Lean2Agda/Main.lean`, the shell).  The module map is
   `docs/translator/architecture.md`.
+  `corpus/`: Mathlib declarations translated by hand, one directory per
   entry with the Lean statement and exported term, the idiomatic Agda,
   and notes; the translator's test oracle.  `corpus/SCHEMA.md` defines
   an entry and `corpus/manifest.json`, and `corpus/README.md` says how
   to translate one.
+  `atlas/`: per-declaration records of axioms, computability and kernel
   features, as NDJSON, with their schema.
+  `scripts/python/`: stdlib-only Python for checking the corpus,
   reporting on the atlas and driving Agda; every pure function has a
   test, under `scripts/python/tests/`.  Use the `_utils` package
   (copied from agda-algebras) rather than reimplementing it: its
   `Result` has `is_ok` and `is_err` as properties, not methods.  This
   copy fixed the upstream trap in which `unwrap` treated
   `Result.ok(None)` as an error; the other copies still have it.
+  `docs/`: the roadmap, the design records under `docs/adr/`, the
   foundational notes under `docs/foundations/`, the register of
   findings about Lean's internals `docs/lean-findings.md`, the reports
   under `docs/reports/`, and the engine's command reference
   `docs/HowToRun.md`.

## Conventions

+  Python follows the functional house style: total functions, `Result`
   values rather than exceptions for control flow, frozen dataclasses,
   type annotations everywhere, a `File:` header docstring in every
   file, and a test for every pure function.
+  Lean code keeps a pure core with IO at the edges, a `File:` header
   comment in every file, and small named definitions over large ones.
+  Agda in the corpus declares its flags in an `OPTIONS` pragma; the
   default is `--safe --cubical-compatible`, with `--safe --cubical
   --guardedness` for the cubical variants (see the gotcha below).
   Emitted Agda targets Agda 2.8.0.
+  Design decisions are ADRs under `docs/adr/`: a plain title, an
   executive summary, one section per decision area with Decision,
   Evidence and Status, a numbered decision log, reference-style links,
   and a companion note beside the component the record is about.
+  Markdown: `+` bullets in prose files, wrapped at about 80 columns;
   GitHub issue and PR bodies are not hard-wrapped, and issue numbers in
   them are written as reference links `[#N]`.  Two spaces after a
   sentence-ending period.  No em-dashes in prose (the roadmap's
   `### Milestone N — Title` headings and label entries are the engine's
   grammar, not prose).  American spelling.  Never bold punctuation.
+  Git identity is the human author's; provenance of AI-assisted
   changes goes in a line of the commit body, never in a trailer.
+  Anything questionable a session finds about Lean's kernel,
   elaborator or tooling (a possible inconsistency, a trusted tool that
   answers wrongly, an assumption a proof can make unseen), and any such
   question checked and found sound, gets an entry in
   `docs/lean-findings.md` with its evidence, and the session's final
   message says so.

## Environment gotchas

+  lean4-nix lags Lean releases by about one version; `lean-toolchain`
   names the newest version it carries.  Pinning Mathlib means pinning
   the Mathlib tag that matches that Lean version, not master.
+  The Nix shellHook rewrites `.agda/libraries` on every entry; it is
   gitignored.  Set `AGDA_UNIMATH_ROOT`, `AGDA_TYPETOPOLOGY_ROOT` or
   `AGDA_ALGEBRAS_ROOT` before entering the shell to register those
   libraries too.
+  A file that imports the cubical library must enable `--guardedness`:
   the library's own `.agda-lib` flags include it, and Agda treats it as
   infective, so `{-# OPTIONS --safe --cubical #-}` alone fails with
   `InfectiveImport` on the first `Cubical.*` import.
+  In GitHub Actions, set `NO_ENV_PREFIX=1` on engine invocations: the
   engine strips `GH_TOKEN` by default, which is how Actions
   authenticates.
+  The default shell needs about 11 GB in the store plus, on a cold
   run, a second copy of the unpacked Lean release while lean4-nix
   builds it.  The GitHub runner had about 14 GB of free disk in October
   2026 and 86 to 88 GB from November (run `42550014869`: 86 GB free,
   112 GB once a step had deleted the runner image's largest
   preinstalled toolchains, 101 GB once the shell was in), so the
   binding limit is now the job's time, not its disk.  The `nix` jobs
   no longer delete those toolchains (M2-17: on run `49219516789` that
   step took 69 s, with 87 GB free before it, and the job used 11 GB).
   Keep Mathlib's cache and other large downloads out of the `nix`
   jobs; the `goldens` workflow fetches
   the cache and prints the runner's disk and memory first (run
   `45520228058`: 4 processors, 16 GB of memory, 88 GB free, 113 GB
   after the deletions, 96 GB with the shell and the cache).
