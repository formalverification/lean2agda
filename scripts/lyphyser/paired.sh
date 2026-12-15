#!/usr/bin/env bash
# File: scripts/lyphyser/paired.sh
#
# Time Agda on both tools' outputs for the same trees, back to back, so
# that both see the same load: lyphyser/lean2agda's one file, as run.sh
# left it, and this translator's final tree, as `make goldens RESULTS=DIR`
# left it (DIR/NAME/kept), for issue M2-10 (docs/related-work.md,
# "lyphyser/lean2agda: the comparison").  From the repository's root:
#
#   nix develop .#agda --command scripts/lyphyser/paired.sh LYP OURS ROUNDS NAME...
#
# where LYP is run.sh's OUT and OURS the goldens' RESULTS; the table goes
# to LYP/paired.tsv, since the shell's banner shares standard output.
# Each round checks every NAME three ways, each cold: lyphyser's file
# alone (a fresh copy), and our tree with `agda_check.py --fresh` at -j 1
# and at -j 4.  Every Agda run has the same bounds, the ones the checker
# gives one module: GHC's heap at HEAP (8G) and the clock at LIMIT seconds
# (3600).  It writes a TSV line per check: the round, the tree, which
# check, the one-minute load average before it, the wall seconds, the Agda
# seconds summed over the tree's modules (the file's own for lyphyser's),
# the largest peak in MiB, and the result: pass, fail, heap or timeout
# (for our tree, the first module's that did not pass).
set -uo pipefail
# The comparison is pinned and measured on x86_64-linux alone (flake.nix).
[[ "$(uname -s) $(uname -m)" == "Linux x86_64" ]] || {
  echo "paired.sh: the comparison runs on x86_64-linux only (flake.nix); this is $(uname -s) $(uname -m)" >&2
  exit 2
}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
heap="${HEAP:-8G}"
limit="${LIMIT:-3600}"
agda_cmd="${AGDA:-agda}"
if [[ $# -lt 4 ]]; then
  echo "usage: paired.sh LYP OURS ROUNDS NAME..." >&2
  exit 2
fi
lyp=$1 ours=$2 rounds=$3
shift 3
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
load() { cut -d ' ' -f 1 /proc/loadavg; }
exec > "$lyp/paired.tsv"

printf 'round\ttree\tcheck\tload\twall_s\tagda_s\tpeak_mib\tresult\n'
for round in $(seq 1 "$rounds"); do
  for name in "$@"; do
    dir="$scratch/$round-$name"
    mkdir -p "$dir"
    cp "$lyp/$name/Out.agda" "$dir/Out.agda"
    before=$(load)
    # GNU time writes "Command exited with non-zero status N" above its
    # format line when the command fails, so the line read is the last.
    (cd "$dir" && /usr/bin/env time -f '%x %e %M' -o time.txt \
       timeout "$limit" "$agda_cmd" +RTS "-M$heap" -RTS Out.agda > agda.txt 2>&1)
    read -r status wall kb < <(tail -n 1 "$dir/time.txt")
    case "$status" in
      0) result=pass ;;
      124) result=timeout ;;
      251) result=heap ;;
      *) result=fail ;;
    esac
    # The scratch directory goes at exit, so the reason is printed here.
    [[ "$result" == pass ]] || {
      echo "paired.sh: Agda on $name's file: $result; its output ends:" >&2
      tail -n 5 "$dir/agda.txt" >&2
    }
    printf '%s\t%s\tlyphyser\t%s\t%s\t%s\t%s\t%s\n' "$round" "$name" "$before" "$wall" "$wall" $((kb / 1024)) "$result"
    for jobs in 1 4; do
      before=$(load)
      python3 "$root/scripts/python/agda_check.py" --fresh --json --heap "$heap" --timeout "$limit" -j "$jobs" \
        --agda "$agda_cmd" "$ours/$name/kept" > "$dir/ours-$jobs.json" ||
        echo "paired.sh: our tree $name did not pass at -j $jobs" >&2
      python3 - "$dir/ours-$jobs.json" "$round" "$name" "$jobs" "$before" <<'EOF'
import json, sys
path, rnd, name, jobs, before = sys.argv[1:]
d = json.load(open(path))
mods = d["modules"]
result = next((m["result"] for m in mods if m["result"] != "pass"), "pass")
# A module skipped after a failure has no seconds and no peak.
print(f"{rnd}\t{name}\tours -j {jobs}\t{before}\t{d['wall_seconds']:.2f}\t"
      f"{sum(m['seconds'] or 0 for m in mods):.2f}\t{max(m['peak_kib'] or 0 for m in mods) // 1024}\t{result}")
EOF
    done
  done
done
