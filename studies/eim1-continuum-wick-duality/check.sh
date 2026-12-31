#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

python3 -I -B verify_continuum_wick_duality.py > "$tmp/r1"
python3 -I -O -B verify_continuum_wick_duality.py > "$tmp/r2"
python3 -I -B -W error verify_continuum_wick_duality.py > "$tmp/r3"
cmp -s "$tmp/r1" "$tmp/r2"
cmp -s "$tmp/r1" "$tmp/r3"
tail -n 1 "$tmp/r1"
printf '%s  %s\n' '9dd16514560b5b3fd35513c06ef02585f71b914b7a7f7567a0fc57959392dd73' "$tmp/r1" | sha256sum -c -
sha256sum -c SHA256SUMS
echo "ALL_CHECKS_PASS=1"
