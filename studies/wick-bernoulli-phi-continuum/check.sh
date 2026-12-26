#!/usr/bin/env bash
# Runs the verifier and the mutation suite in three Python modes at once and compares them byte for byte.
set -euo pipefail

cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

three_modes() {
  local script=$1 out=$2 pid pids=()
  python3 -I -B "$script" > "$tmp/$out.1" & pids+=($!)
  python3 -I -O -B "$script" > "$tmp/$out.2" & pids+=($!)
  python3 -I -B -W error "$script" > "$tmp/$out.3" & pids+=($!)
  for pid in "${pids[@]}"; do
    wait "$pid" || { echo "FAILED: $script"; cat "$tmp/$out".*; exit 1; }
  done
  cmp "$tmp/$out.1" "$tmp/$out.2"
  cmp "$tmp/$out.1" "$tmp/$out.3"
}

three_modes verify_wick_continuum_phi.py verify
three_modes mutation_suite.py mutate

# The hashes quoted in the README must be the ones this run produced.
payload=$(tail -n 1 "$tmp/verify.1")
verify_sha=$(sha256sum < "$tmp/verify.1" | cut -d' ' -f1)
mutate_sha=$(sha256sum < "$tmp/mutate.1" | cut -d' ' -f1)
for quoted in "$payload" "$verify_sha" "$mutate_sha"; do
  grep -qF "$quoted" README.md || { echo "FAILED: README does not quote $quoted"; exit 1; }
done

echo "$payload"
echo "VERIFY_STDOUT_SHA256=$verify_sha"
echo "MUTATION_STDOUT_SHA256=$mutate_sha"
tail -n 2 "$tmp/mutate.1"
sha256sum -c SHA256SUMS
echo "ALL_CHECKS_PASS=1"
