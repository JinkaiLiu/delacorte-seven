#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
export PATH="$root/.lean-env/lean-4.33.1-darwin_aarch64/bin:$PATH"
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
mkdir -p "$build_dir/OMAStatements"
cp "$root/sources/seven/S_oeis_a261177.lean" "$build_dir/OMAStatements/"
cd "$root/.lean-env/mathlib4"
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lake env bash -s -- "$build_dir" "$root" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -o OMAStatements/S_oeis_a261177.olean OMAStatements/S_oeis_a261177.lean
lean -j1 -DwarningAsError=true "$2/research/LabelSymmetry.lean" | tee audit.txt
for name in runner_up_attained label_automorphism_iff val_relabel; do
    grep -Fxq "'DelacorteOrbit.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.txt
done
BUILD
