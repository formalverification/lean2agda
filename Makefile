# File: Makefile
#
# The project's command-line surface.  Two groups of targets:
#
#   roadmap   populate / update / lint operate on docs/GITHUB_PROJECT.md
#             through the github-project engine, which has exactly one home
#             (the williamdemeo/github-project repository) and is found here
#             through whichever channel is available, in order:
#               path      gh-project-* CLIs on PATH (the Nix dev shell)
#               checkout  GHPROJECT_DIR points at a checkout of the engine
#             (A `local` mode exists for template copies that have not run
#             `make init`; this project has.)
#   project   doctor / check / test / corpus-check / corpus-tables / atlas are
#             the project's own targets.
#   lean      lean-cache / lean-build / lean-smoke run Lake in translator/,
#             the Lake package that carries Mathlib (docs/pinning.md).
#
# Variables:
#   PLAN           plan file            (default: docs/GITHUB_PROJECT.md)
#   REPO           owner/name override  (default: the plan file's
#                                        **Repository**: header)
#   PYTHON         interpreter          (default: python3)
#   CORPUS_TIMEOUT seconds corpus-check allows each Agda file (default: 300)
#   OUT            a tree `lake exe lean2agda --out` wrote, for check-output
#   JOBS           Agda processes check-output runs at once (default: half
#                  the processors); goldens' and scaffold-corpus' (default: 4)
#   GOLDENS        names of translator/tests/goldens.txt for goldens
#                  (default: all)
#   RESULTS        directory where goldens keeps each tree's work and the
#                  tables (default: a scratch directory, removed)
#   SHARD          K/N: test-translator runs only shard K of the N shards
#                  of translator/tests/run.sh, as each CI job does
#                  (default: every shard)
#   GHPROJECT_DIR  engine checkout path (checkout channel only)
#   NO_ENV_PREFIX  set (to anything) wherever gh authenticates *through*
#                  GH_TOKEN/GITHUB_TOKEN; GitHub Actions included.

PYTHON ?= python3
PLAN   ?= docs/GITHUB_PROJECT.md
REPO   ?=
GHPROJECT_DIR ?=
AGDA   ?= agda
LEAN   ?= lean
LAKE   ?= lake
CORPUS_TIMEOUT ?= 300
OUT ?=
JOBS ?=
ATLAS ?=
GOLDENS ?=
RESULTS ?=
SHARD ?=

FLAGS := $(if $(REPO),--repo $(REPO)) $(if $(NO_ENV_PREFIX),--no-env-prefix)

ifneq (,$(wildcard scripts/gh_project_populate.py))
  ENGINE_MODE := local
  POPULATE := $(PYTHON) scripts/gh_project_populate.py
  UPDATE   := $(PYTHON) scripts/gh_project_update.py
  LINT     := $(PYTHON) scripts/gh_project_lint.py
else ifneq (,$(shell command -v gh-project-update 2>/dev/null))
  ENGINE_MODE := path
  POPULATE := gh-project-populate
  UPDATE   := gh-project-update
  LINT     := gh-project-lint
else ifneq (,$(wildcard $(GHPROJECT_DIR)/scripts/gh_project_populate.py))
  ENGINE_MODE := checkout
  POPULATE := $(PYTHON) $(GHPROJECT_DIR)/scripts/gh_project_populate.py
  UPDATE   := $(PYTHON) $(GHPROJECT_DIR)/scripts/gh_project_update.py
  LINT     := $(PYTHON) $(GHPROJECT_DIR)/scripts/gh_project_lint.py
else
  ENGINE_MODE := missing
endif

.PHONY: help populate-dry populate update update-check lint \
        doctor check check-output test test-python test-translator test-unit corpus-check corpus-tables atlas \
	scaffold-corpus goldens goldens-update \
	test-naming-atlas \
        lean-cache lean-build lean-smoke \
        guard-gh guard-engine engine-mode
.DEFAULT_GOAL := help

# In `path` mode the resolved CLI is a Nix wrapper carrying its own `gh`,
# so the ambient PATH is not probed; the CLI reports its own error if gh is
# absent.  checkout mode runs bare python3 scripts and does need ambient gh.
ifeq ($(ENGINE_MODE),path)
GH_GUARD :=
else
GH_GUARD := guard-gh
endif

help: ## Show this help
	@grep -hE '^[a-zA-Z][a-zA-Z0-9_-]*:.*## ' $(MAKEFILE_LIST) \
	  | awk 'BEGIN {FS = ":.*## "} {printf "  \033[1m%-14s\033[0m %s\n", $$1, $$2}'

# ---- roadmap -------------------------------------------------------------

populate-dry: guard-engine $(GH_GUARD) ## Preview what populate would create (no mutations)
	$(POPULATE) $(PLAN) $(FLAGS) --dry-run

populate: guard-engine $(GH_GUARD) ## Create labels, milestones, issues on GitHub from $(PLAN)
	$(POPULATE) $(PLAN) $(FLAGS)

update: guard-engine $(GH_GUARD) ## Rewrite $(PLAN)'s generated regions from live GitHub state
	$(UPDATE) $(PLAN) $(FLAGS)

update-check: guard-engine $(GH_GUARD) ## Report whether $(PLAN) is stale without writing
	$(UPDATE) $(PLAN) $(FLAGS) --check

lint: guard-engine ## Validate $(PLAN)'s structure (no network)
	$(LINT) $(PLAN)

# ---- project -------------------------------------------------------------

# $(call probe,NAME,COMMAND) is a shell fragment for doctor's first recipe
# line.  It prints NAME and the first line COMMAND writes, or MISSING when
# COMMAND fails or writes nothing; in that case it also appends NAME to
# $$missing.  The status tested is COMMAND's own: in a pipeline such as
# `gh --version | head -n 1 || echo MISSING` it is head's, so MISSING could
# never appear.  The engine has no --version, so doctor runs its lint CLI's
# --help instead: an engine that is found but cannot start fails as well.
probe = v=$$($(2) 2>/dev/null) && [ -n "$$v" ] \
  || { v=MISSING; missing="$$missing $(1)"; }; \
  printf '%-8s: %s\n' '$(1)' "$$(printf '%s\n' "$$v" | head -n 1)";

doctor: ## Print tool versions; fail, naming each missing tool or Agda library or a split Lean pin
	@missing=; \
	  $(call probe,lean,$(LEAN) --version) \
	  $(call probe,lake,$(LAKE) --version) \
	  $(call probe,agda,$(AGDA) --version) \
	  $(call probe,python,$(PYTHON) --version) \
	  $(call probe,gh,gh --version) \
	  $(call probe,jq,jq --version) \
	  if [ '$(ENGINE_MODE)' != missing ] && $(LINT) --help >/dev/null 2>&1; \
	  then e='$(ENGINE_MODE)'; else e=MISSING; missing="$$missing engine"; fi; \
	  printf '%-8s: %s\n' engine "$$e"; \
	  [ -z "$$missing" ] \
	  || { echo "error: missing:$$missing; enter the shell with: nix develop"; exit 1; }
	@cmp -s lean-toolchain translator/lean-toolchain \
	  || { echo "error: translator/lean-toolchain differs from lean-toolchain;"; \
	       echo "       it should be a symlink to it (docs/pinning.md)"; exit 1; }; \
	  echo "lean-toolchain: $$(cat lean-toolchain), also read by translator/"
	@tmp=$$(mktemp -d) || exit 1; bad=; \
	  printf '{-# OPTIONS --safe --cubical-compatible #-}\nmodule Doctor where\nopen import Data.Nat using (ℕ)\n' > "$$tmp/Doctor.agda"; \
	  printf '{-# OPTIONS --safe --cubical --guardedness #-}\nmodule DoctorCubical where\nopen import Cubical.Foundations.Prelude using (Type)\n' > "$$tmp/DoctorCubical.agda"; \
	  (cd "$$tmp" && $(AGDA) Doctor.agda) || bad="$$bad standard-library"; \
	  (cd "$$tmp" && $(AGDA) DoctorCubical.agda) || bad="$$bad cubical"; \
	  rm -rf "$$tmp"; \
	  [ -z "$$bad" ] \
	  || { echo "error: Agda could not resolve:$$bad (see above)"; exit 1; }; \
	  echo "agda libraries: standard-library and cubical resolve"

# check grows with the project: the emitted-Agda checker of issue M2-8
# joins corpus-check when OUT names a tree.  No tree checks whole yet:
# until the recursors and quotients compute, every closure's scaffold
# holds declarations Agda refuses, which agda_check.py --refusals lists.
check: corpus-check $(if $(OUT),check-output) ## Type-check the corpus, and the tree OUT when set

test: test-python test-translator ## Run the Python suite and translator tests

test-python: ## Run the Python test suite without Lean or Agda
	$(PYTHON) -m unittest discover -s scripts/python/tests -t scripts/python

test-translator: ## Check translator semantics, golden outputs, and command-line failures (SHARD=K/N: one shard)
	LAKE="$(LAKE)" LEAN="$(LEAN)" AGDA="$(AGDA)" SHARD="$(SHARD)" bash translator/tests/run.sh

# test-translator runs this too, before the checks that need Agda.
test-unit: ## Run the translator's Lean unit checks alone (lake test in translator/)
	cd translator && $(LAKE) test

test-naming-atlas: ## Check injectivity on a pinned atlas (set ATLAS=path/to/file.ndjson)
	@test -n "$(ATLAS)" || { echo 'error: set ATLAS to the pinned atlas NDJSON file'; exit 2; }
	cd translator && $(LAKE) exe naming-check-atlas "$(abspath $(ATLAS))"

# The driver of issue M2-8 (docs/translator/modules.md): check the tree
# that `lake exe lean2agda --out DIR` wrote, one Agda process per module,
# each once the modules it imports have checked, JOBS at a time, with
# each module's time and peak memory.  Run inside the Nix shell.
check-output: ## Check an emitted Agda tree module by module (OUT=dir, JOBS=n)
	@test -n "$(OUT)" || { echo 'error: set OUT to a directory lake exe lean2agda --out wrote'; exit 2; }
	$(PYTHON) scripts/python/agda_check.py --agda $(AGDA) $(if $(JOBS),-j $(JOBS)) "$(OUT)"

# Run inside the Nix shell: the checker runs `agda` from each translated
# entry's agda/ directory with no flags of its own, so each file checks
# under its OPTIONS pragma against the libraries the shell registers.
corpus-check: ## Type-check every translated corpus entry under the flags its files declare
	$(PYTHON) scripts/python/corpus_check.py --agda $(AGDA) --timeout $(CORPUS_TIMEOUT)

# The tables corpus/README.md and the gap report of issue M1-10
# (docs/foundations/gap-report-corpus.md) carry, printed from the manifest
# and the entries' files: features by entry, and the sizes of each export
# and Agda file.  Each table is headed by a comment naming the command that
# prints it alone; a test keeps the README's coverage table current.
corpus-tables: ## Print the corpus's coverage, matrix and size tables from the manifest
	$(PYTHON) scripts/python/corpus_tables.py

# The axiom atlas (issue M1-11; atlas/README.md): `lake exe atlas` writes a
# record per constant of the pinned Mathlib to atlas/, then the report goes
# to docs/reports/.  It needs Mathlib's cache in translator/.lake (make
# lean-cache), about 7.5 GiB of memory and three to four minutes.  No CI
# job runs it: the cache is several gigabytes.
atlas: ## Write the axiom atlas of the pinned Mathlib (atlas/) and its report (docs/reports/)
	cd translator && $(LAKE) exe atlas
	$(PYTHON) scripts/python/atlas_report.py

# The golden trees of issue M2-9 (docs/performance.md): every line of
# translator/tests/goldens.txt, the twelve corpus entries and the four
# Init fragments, or those GOLDENS names, translated, run through the
# refusal loop (agda_check.py --refusals), checked fresh in their final
# state, and compared with tests/expected/scaffolds/NAME/; then
# refusal_report.py prints the tables and fails unless every refusal is
# classified by translator/tests/refusal-classes.txt.  Most closures
# import Mathlib, so it needs Mathlib's cache in translator/.lake (make
# lean-cache).  The pull-request job does not run it; the workflow
# .github/workflows/goldens.yml does, nightly and on demand.  The three
# core-Lean entries also run in make test-translator.
GOLDENS_RUN = LAKE="$(LAKE)" AGDA="$(AGDA)" JOBS="$(JOBS)" bash translator/scripts/goldens.sh \
	$(if $(RESULTS),--results "$(abspath $(RESULTS))")

goldens: ## Check the corpus and Init golden trees and print their tables (needs make lean-cache)
	$(GOLDENS_RUN) $(GOLDENS)

goldens-update: ## Rewrite the golden trees goldens compares with (GOLDENS=names, default all)
	$(GOLDENS_RUN) --update $(GOLDENS)

# Issue M2-3's acceptance over the corpus (docs/translator/printing.md),
# now the corpus lines of goldens: each entry's tree printed, checked
# module by module and compared with its golden; the corpus ids that
# translator/tests/goldens.txt holds, all but the three largest closures
# until issue M2-15 adds them.
CORPUS_IDS = $(shell $(PYTHON) -c 'import json; g = {l.split()[0] for l in open("translator/tests/goldens.txt") if l.strip() and not l.startswith("#")}; print(" ".join(e["id"] for e in json.load(open("corpus/manifest.json")) if e["id"] in g))')

scaffold-corpus: ## Check the corpus entries' trees against their goldens (needs make lean-cache)
	$(GOLDENS_RUN) $(CORPUS_IDS)

# ---- lean ----------------------------------------------------------------

# Lake runs in translator/, the package that requires Mathlib; its first
# `lake update --keep-toolchain` creates .lake/packages/ (docs/pinning.md).
# No CI job runs these targets: the cache is several gigabytes.

lean-cache: ## Fetch Mathlib's prebuilt .olean files into translator/.lake (lake exe cache get)
	cd translator && $(LAKE) exe cache get

lean-build: ## Build the translator's Lake package (lake build in translator/)
	cd translator && $(LAKE) build

# lean-smoke checks the cache two ways.  `lake build --no-build Mathlib`
# compiles nothing: it exits with status 3 if any of Mathlib's modules, or
# of its dependencies', is out of date, which is how a missing file or a
# cache built by another Lean would show; a plain `lake build` would start
# compiling Mathlib instead.  Smoke.lean then loads the files.
lean-smoke: ## Check that Mathlib's cache is complete and loads (lake build --no-build, #print axioms)
	cd translator && $(LAKE) build --no-build Mathlib
	cd translator && $(LAKE) env $(LEAN) scripts/Smoke.lean

# ---- plumbing ------------------------------------------------------------

engine-mode: ## Print which engine channel this invocation resolved (debugging)
	@echo "$(ENGINE_MODE)"

guard-engine:
ifeq ($(ENGINE_MODE),missing)
	@echo "error: the github-project engine was not found.  Provide it via one of:"; \
	echo "  - Nix: enter the dev shell (nix develop) wired by this flake's"; \
	echo "    github-project input, so the gh-project-* CLIs are on PATH"; \
	echo "  - checkout: clone https://github.com/williamdemeo/github-project"; \
	echo "    and pass GHPROJECT_DIR=/path/to/that/clone"; \
	exit 1
endif

guard-gh:
	@command -v gh >/dev/null || { \
	  echo "error: the GitHub CLI (gh) is required for this target."; \
	  echo "       https://cli.github.com/  (or: nix develop)"; \
	  exit 1; \
	}
