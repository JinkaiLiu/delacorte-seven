#!/usr/bin/env bash
# Replay the small standalone proof from scratch. No PB solver or Lean is needed.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$root"
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
test "$(python3 -B research/score.py evidence/contest-board.txt)" = 57192
test "$(python3 -B research/score.py evidence/runner-up/57190.txt)" = 57190
echo "Witness scores 57192 and 57190 verified."
python3 -B research/layouts.py 57191 > "$build_dir/layouts.txt"
c++ -O3 -std=c++17 research/census.cpp -o "$build_dir/search"
"$build_dir/search" "$build_dir/layouts.txt" 57191 > "$build_dir/boards.txt"
diff -u evidence/runner-up/boards.txt "$build_dir/boards.txt"
diff -u evidence/census/boards.txt "$build_dir/boards.txt"
python3 -B research/orbit.py
