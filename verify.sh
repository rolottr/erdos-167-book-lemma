#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

echo "== checking that Challenge.lean copies the definitions word for word and states what Solution.lean proves (scripts/check_statements.py)"
python3 -I -B scripts/check_statements.py

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== elaborating Challenge.lean (exactly 4 deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
cat "$tmp/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq 4 ] || { echo "FAIL: expected 4 sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmp/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the 4 statement holes"

echo "== building the proof modules and Solution (single-threaded)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Pinned BookCore BookInequality Book Sharp
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Solution

echo "== running Lean 4 gate (source scan, build, pinned packages, leanchecker kernel replay, out-of-band axiom audit of the 4 public and 4 backing theorems)"
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --module Pinned \
  --module BookCore \
  --module BookInequality \
  --module Book \
  --module Sharp \
  --module Solution \
  --theorem Book167.book_inequality \
  --theorem Book167.book_lemma \
  --theorem Book167.book_erdos_167 \
  --theorem Book167.K4_sharp \
  --theorem Book167.book_inequality_thm \
  --theorem Book167.book_lemma_thm \
  --theorem Book167.book_erdos_167_thm \
  --theorem Book167.K4_sharp_thm

echo "RESULT: PASS"
