#!/usr/bin/env bash
# File: scripts/lyphyser/build.sh
#
# Build lyphyser/lean2agda at its last commit, with its own toolchain and
# its own Batteries, for the differential comparison of issue M2-10
# (docs/related-work.md, "lyphyser/lean2agda: the comparison"); and fetch
# the Mathlib revision the comparison reads at that toolchain, with its
# prebuilt cache.  Nothing is built inside this repository: the clones
# live in a cache directory, LYPHYSER_CACHE, by default
# ${XDG_CACHE_HOME:-~/.cache}/lean2agda.
#
#   scripts/lyphyser/build.sh [--no-mathlib]
#
# Run it outside this repository's dev shell (and outside direnv), whose
# lean and lake are the project's v4.33.1: it enters the flake beside this
# file, whose lean and lake are v4.12.0-rc1.  The pins are as follows:
#
#   the tool     fbd86b6 (2024-09-13), its lake-manifest.json pinning
#                Batteries at 46fed98
#   Lean         v4.12.0-rc1, the official release binary (flake.nix)
#   Mathlib      bb7a63b (2024-09-13), the last commit of master before
#                the tool's last commit; its toolchain is v4.12.0-rc1 and
#                its lake-manifest.json pins the same Batteries, 46fed98
#
# Mathlib comes from its cache (`lake exe cache get`), never from a build:
# `lake build --no-build Mathlib` fails the script if any file is missing.
# The script prints the tool's binary and the Mathlib directory.
set -euo pipefail
# The comparison is pinned and measured on x86_64-linux alone (flake.nix).
[[ "$(uname -s) $(uname -m)" == "Linux x86_64" ]] || {
  echo "build.sh: the comparison runs on x86_64-linux only (flake.nix); this is $(uname -s) $(uname -m)" >&2
  exit 2
}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cache="${LYPHYSER_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/lean2agda}"
tool_repo=https://github.com/lyphyser/lean2agda
tool_rev=fbd86b6d808340206c71341a66a6f64f793bfced
mathlib_repo=https://github.com/leanprover-community/mathlib4
mathlib_rev=bb7a63b178faf351bca345ac4a11aef5de9820ec
batteries_rev=46fed98b5cac2b1ea64e363b420c382ed1af0d85
tool="$cache/lyphyser-lean2agda"
mathlib="$cache/mathlib-bb7a63b"
with_mathlib=1
case "${1:-}" in
  --no-mathlib) with_mathlib= ;;
  "") ;;
  *) echo "build.sh: unknown argument $1" >&2; exit 2 ;;
esac
mkdir -p "$cache"

# A pinned checkout: fetch the one commit, check it out detached, and
# refuse a tree that differs from it.
checkout() {
  local dir=$1 repo=$2 rev=$3
  if [[ ! -d "$dir/.git" ]]; then
    git init -q "$dir" && git -C "$dir" remote add origin "$repo"
  fi
  git -C "$dir" fetch -q --depth 1 origin "$rev" &&
    git -C "$dir" checkout -q --detach "$rev" &&
    [[ "$(git -C "$dir" rev-parse HEAD)" == "$rev" ]] &&
    git -C "$dir" diff --quiet HEAD
}

in_shell() { nix develop "$here" --command bash -c "$1"; }

checkout "$tool" "$tool_repo" "$tool_rev"
start=$(date +%s)
in_shell "cd '$tool' && lake build"
echo "build.sh: the tool built in $(( $(date +%s) - start )) s"
[[ "$(git -C "$tool/.lake/packages/batteries" rev-parse HEAD)" == "$batteries_rev" ]]

if [[ -n "$with_mathlib" ]]; then
  checkout "$mathlib" "$mathlib_repo" "$mathlib_rev"
  start=$(date +%s)
  in_shell "cd '$mathlib' && lake exe cache get && lake build --no-build Mathlib"
  echo "build.sh: Mathlib's cache fetched and checked in $(( $(date +%s) - start )) s"
  [[ "$(git -C "$mathlib/.lake/packages/batteries" rev-parse HEAD)" == "$batteries_rev" ]]
fi
echo "tool: $tool/.lake/build/bin/lean2agda"
if [[ -n "$with_mathlib" ]]; then echo "mathlib: $mathlib"; fi
