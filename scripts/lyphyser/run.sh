#!/usr/bin/env bash
# File: scripts/lyphyser/run.sh
#
# Run lyphyser/lean2agda on the trees of trees.txt, beside this file, and
# check each output under this project's Agda, for the differential
# comparison of issue M2-10 (docs/related-work.md, "lyphyser/lean2agda:
# the comparison").  build.sh must have run first.
#
#   nix develop .#agda --command scripts/lyphyser/run.sh OUT [NAME...]
#
# from the repository's root: the shell gives Agda 2.8.0, and the script
# puts the tool's Lean v4.12.0-rc1 (the flake beside it) first on PATH for
# the steps that read Lean.  For each tree NAME it writes OUT/NAME/:
#
#   roots.txt         the declarations the tool was given
#   closure.txt       their closure at v4.12.0-rc1, counted by Closure.lean
#                     as this project's translator counts it
#   tool.txt          the tool's standard error and its time and peak
#   Out.agda          the tool's output, one file
#   stats.txt         bytes, lines, declarations by kind, level instances,
#                     the Lean constants they instantiate, the
#                     deduplication pass's constants, and the postulates
#   agda.txt          Agda's output, with each declaration named as it is
#                     checked (-v tc.decl:5), so that a run stopped by the
#                     heap or the clock names where it was
#   agda-time.txt     Agda's exit status, wall seconds and peak KB
#
# and a line per tree in OUT/summary.tsv.  Agda runs once on the file,
# cold, under the bounds this project's checker uses for one module: GHC's
# heap at HEAP (8G) and the clock at LIMIT seconds (3600).  The tool runs
# under the same clock (exit 124 when it stops it); it stops with an error
# of its own when it cannot translate a constant, and the script records
# either and goes on.
set -uo pipefail
# The comparison is pinned and measured on x86_64-linux alone (flake.nix).
[[ "$(uname -s) $(uname -m)" == "Linux x86_64" ]] || {
  echo "run.sh: the comparison runs on x86_64-linux only (flake.nix); this is $(uname -s) $(uname -m)" >&2
  exit 2
}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cache="${LYPHYSER_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/lean2agda}"
tool="$cache/lyphyser-lean2agda"
mathlib="$cache/mathlib-bb7a63b"
binary="$tool/.lake/build/bin/lean2agda"
heap="${HEAP:-8G}"
limit="${LIMIT:-3600}"
agda_cmd="${AGDA:-agda}"
if [[ $# -lt 1 ]]; then
  echo "usage: run.sh OUT [NAME...]" >&2
  exit 2
fi
mkdir -p "$1"
out=$(cd "$1" && pwd)
shift
[[ -x "$binary" ]] || { echo "run.sh: no tool at $binary; run build.sh" >&2; exit 2; }
command -v "$agda_cmd" > /dev/null || { echo "run.sh: no $agda_cmd on PATH; run inside nix develop .#agda" >&2; exit 2; }
lean_bin="$(nix build "$here" --no-link --print-out-paths)/bin"
[[ -x "$lean_bin/lean" ]] || { echo "run.sh: the flake at $here gave no lean" >&2; exit 2; }

# A command at the tool's pin: its Lean first on PATH, and LEAN_PATH from
# the Lake package that holds the modules (Mathlib's, or the tool's own
# for core, whose LEAN_PATH adds only Batteries).
at_pin() {
  local dir=$1
  shift
  (cd "$dir" && PATH="$lean_bin:$PATH" lake env "$@")
}

# The counts of one output file, as `key value` lines.  The tool prints a
# comment line (`--def`, `--theorem`, `--record`, ...) before each
# declaration; the declaration's name is the first word of the next line
# that is not `postulate`.  An instance is named `Lean:name#letters`, one
# letter per level clause, and the deduplication pass's constants `#N`,
# or `#N#letters` when the subterm they share mentions a level.  A
# postulate is printed as a block (`postulate` on a line of its own) or on
# one line (`postulate propext : ...`).
stats() {
  local file=$1
  printf 'bytes %s\n' "$(wc -c < "$file")"
  printf 'lines %s\n' "$(wc -l < "$file")"
  awk '
    /^--(def|theorem|axiom|opaque|quot|inductive|record|recursor)( |$)/ {
      kind = substr($1, 3); kinds[kind]++; decls++
      getline line; post = 0
      if (line == "postulate") { getline line; post = 1 }
      else if (line ~ /^postulate /) { sub(/^postulate /, "", line); post = 1 }
      sub(/^ +/, "", line); split(line, w, " "); name = w[1]
      if (name ~ /^#[0-9]+(#[a-z]*)?$/) { dedup++ }
      else {
        instances++
        base = name; sub(/#[a-z]*$/, "", base); constants[base] = 1
      }
      if (post) { postulates++; plist = plist " " name }
    }
    END {
      printf "declarations %d\n", decls
      for (k in kinds) printf "kind.%s %d\n", k, kinds[k]
      n = 0; for (c in constants) n++
      printf "instances %d\nconstants %d\ndedup %d\npostulates %d\npostulated%s\n", instances, n, dedup, postulates, plist
    }' "$file"
}

value() { awk -v k="$1" '$1 == k { print $2 }' "$2"; }

printf 'tree\troots\tclosure\ttool_exit\ttool_s\ttool_kb\tbytes\tlines\tdeclarations\tinstances\tconstants\tdedup\tpostulates\tagda_exit\tagda_s\tagda_kb\tfirst_error\n' \
  > "$out/summary.tsv"
while read -r name args <&3; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  if [[ $# -gt 0 ]] && ! printf '%s\n' "$@" | grep -qxF -- "$name"; then continue; fi
  dir="$out/$name"
  rm -rf "$dir"
  mkdir -p "$dir"
  read -r -a words <<< "$args"
  modules=()
  decls=()
  seen_sep=
  for w in "${words[@]}"; do
    if [[ "$w" == "--" ]]; then seen_sep=1
    elif [[ -n "$seen_sep" ]]; then decls+=("$w")
    else modules+=("$w")
    fi
  done
  if [[ "${modules[0]}" == Mathlib* ]]; then pkg="$mathlib"; else pkg="$tool"; fi

  # The roots, and their closure at the tool's pin.
  if [[ ${#decls[@]} -gt 0 ]]; then
    printf '%s\n' "${decls[@]}" > "$dir/roots.txt"
  else
    at_pin "$pkg" lean --run "$here/Closure.lean" roots "${modules[@]}" : > "$dir/roots.txt"
  fi
  mapfile -t roots < "$dir/roots.txt"
  at_pin "$pkg" lean --run "$here/Closure.lean" "${modules[@]}" : "${roots[@]}" > "$dir/closure.txt" 2>&1

  # The tool.
  at_pin "$pkg" /usr/bin/env time -f 'exit %x wall %e peak_kb %M' \
    timeout "$limit" "$binary" "${modules[@]}" -- "${roots[@]}" > "$dir/Out.agda" 2> "$dir/tool.txt"
  tool_line=$(tail -n 1 "$dir/tool.txt")
  tool_exit=$(awk '{ print $2 }' <<< "$tool_line")
  stats "$dir/Out.agda" > "$dir/stats.txt"

  # Agda, cold, on the one file.
  rm -rf "$dir/_build"
  (cd "$dir" && /usr/bin/env time -f 'exit %x wall %e peak_kb %M' -o agda-time.txt \
     timeout "$limit" "$agda_cmd" +RTS "-M$heap" -RTS -v tc.decl:5 Out.agda > agda.txt 2>&1)
  agda_line=$(tail -n 1 "$dir/agda-time.txt")
  first_error=$(grep -m 1 -E 'error: \[|^Out\.agda:[0-9]|Heap exhausted|heap overflow' "$dir/agda.txt" | tr '\t' ' ' | cut -c1-200)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$name" "${#roots[@]}" "$(value closure "$dir/closure.txt")" \
    "$tool_exit" "$(awk '{ print $4 }' <<< "$tool_line")" "$(awk '{ print $6 }' <<< "$tool_line")" \
    "$(value bytes "$dir/stats.txt")" "$(value lines "$dir/stats.txt")" \
    "$(value declarations "$dir/stats.txt")" "$(value instances "$dir/stats.txt")" \
    "$(value constants "$dir/stats.txt")" "$(value dedup "$dir/stats.txt")" \
    "$(value postulates "$dir/stats.txt")" \
    "$(awk '{ print $2 }' <<< "$agda_line")" "$(awk '{ print $4 }' <<< "$agda_line")" \
    "$(awk '{ print $6 }' <<< "$agda_line")" "${first_error:-}" >> "$out/summary.tsv"
  printf '%s: tool exit %s, %s lines; Agda %s\n' "$name" "$tool_exit" \
    "$(value lines "$dir/stats.txt")" "$agda_line"
done 3< "$here/trees.txt"
