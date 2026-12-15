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
# alone (a fresh copy, under GHC's heap at HEAP, 8G), and our tree with
# `agda_check.py --fresh` at -j 1 and at -j 4.  It writes a TSV line per
# check: the round, the tree, which check, the one-minute load average
# before it, the wall seconds, the Agda seconds summed over the tree's
# modules (the file's own for lyphyser's), and the largest peak in MiB.
set -uo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
heap="${HEAP:-8G}"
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

printf 'round\ttree\tcheck\tload\twall_s\tagda_s\tpeak_mib\n'
for round in $(seq 1 "$rounds"); do
  for name in "$@"; do
    dir="$scratch/$round-$name"
    mkdir -p "$dir"
    cp "$lyp/$name/Out.agda" "$dir/Out.agda"
    before=$(load)
    (cd "$dir" && /usr/bin/env time -f '%e %M' -o time.txt \
       "$agda_cmd" +RTS "-M$heap" -RTS Out.agda > agda.txt 2>&1) ||
      echo "paired.sh: Agda refused $name's file; see $dir/agda.txt" >&2
    read -r wall kb < "$dir/time.txt"
    printf '%s\t%s\tlyphyser\t%s\t%s\t%s\t%s\n' "$round" "$name" "$before" "$wall" "$wall" $((kb / 1024))
    for jobs in 1 4; do
      before=$(load)
      python3 "$root/scripts/python/agda_check.py" --fresh --json --heap "$heap" -j "$jobs" \
        --agda "$agda_cmd" "$ours/$name/kept" > "$dir/ours-$jobs.json" ||
        echo "paired.sh: our tree $name failed at -j $jobs" >&2
      python3 - "$dir/ours-$jobs.json" "$round" "$name" "$jobs" "$before" <<'EOF'
import json, sys
path, rnd, name, jobs, before = sys.argv[1:]
d = json.load(open(path))
mods = d["modules"]
print(f"{rnd}\t{name}\tours -j {jobs}\t{before}\t{d['wall_seconds']:.2f}\t"
      f"{sum(m['seconds'] for m in mods):.2f}\t{max(m['peak_kib'] for m in mods) // 1024}")
EOF
    done
  done
done
