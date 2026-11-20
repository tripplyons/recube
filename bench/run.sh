#!/bin/sh
# Recompile the benchmark DOLs, run each one, and report the guest result and run time.
# Usage: bench/run.sh [name ...]      (default: crc sort matmul mixed)
# Each benchmark runs RUNS times (default 5); the report gives the fastest run.
set -e
cd "$(dirname "$0")/.."
RUNS=${RUNS:-5}
[ $# -gt 0 ] || set -- crc sort matmul mixed
lake build recube
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for p in "$@"; do
  .lake/build/bin/recube --bare "bench/$p.dol" "$out/$p" 2>"$out/$p.log" || { cat "$out/$p.log" >&2; exit 1; }
  best=
  for _ in $(seq "$RUNS"); do
    t=$( { /usr/bin/time -p "$out/$p/game" "bench/$p.dol" >"$out/$p.out"; } 2>&1 | awk '/^real/ { print $2 }' )
    if [ -z "$best" ] || [ "$(echo "$t < $best" | bc)" = 1 ]; then best=$t; fi
  done
  r3=$(awk '/^r0 / { print $8 }' "$out/$p.out")
  printf '%-8s r3 %s  mem1 %s  %ss\n' "$p" "$r3" "$(awk '/^mem1/ { print $2 }' "$out/$p.out")" "$best"
done
