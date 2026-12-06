#!/usr/bin/env bash
set -euo pipefail
: "${1:?Pass a built mathlib4 checkout or a built Lake project that depends on mathlib4.}"
lake_project=$(cd "$1" && pwd -P)
mathlib_dir=$lake_project
if [[ -d "$lake_project/.lake/packages/mathlib/Mathlib" ]]; then
  mathlib_dir="$lake_project/.lake/packages/mathlib"
fi
source_dir=$(cd "$(dirname "$0")" && pwd -P)
test "$(git -C "$mathlib_dir" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
mkdir -p "$build_dir/OMAStatements"
cp "$source_dir/S_oeis_a261177.lean" "$build_dir/OMAStatements/"
cd "$lake_project"
lake env bash -s -- "$source_dir" "$build_dir" <<'BUILD'
set -euo pipefail
src=$1
cd "$2"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 -o OMAStatements/S_oeis_a261177.olean OMAStatements/S_oeis_a261177.lean
for name in DelacorteDivisorVariance DelacorteSevenScore DelacorteSevenCoupled DelacorteSevenResidual DelacorteSevenTwelve DelacorteSevenCertified; do
  cp "$src/$name.lean" .
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
cat > Check.lean <<'LEAN'
import DelacorteSevenCertified
example : OMA.S_oeis_a261177.a 7 ≤ 57254 := DelacorteSevenTwelve.upper_seven
#print axioms DelacorteSevenTwelve.upper_seven
LEAN
lean -j1 -DwarningAsError=true Check.lean | tee audit.txt
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' audit.txt)" = 1
BUILD
