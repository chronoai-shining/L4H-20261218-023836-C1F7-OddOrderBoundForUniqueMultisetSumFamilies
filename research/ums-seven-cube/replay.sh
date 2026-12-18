#!/usr/bin/env bash
set -euo pipefail

research_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
target_dir=$(cd -- "$research_dir/../../lean/targets/proposition" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT

export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
lean_cmd=(elan run leanprover/lean4:v4.35.0 lean --trust=0 -DwarningAsError=true)
(
  cd -- "$target_dir"
  "${lean_cmd[@]}" -o "$build_dir/Target.olean" Target.lean
)

cd -- "$research_dir"
modules=(
  ExtensionCriterion RankThreeWitness OrbitCertificate OrbitRepresentatives
  OrbitStage4 OrbitStage5 OrbitStage6 OrbitStage7
  RankThreeNormalization PrefixRestriction NormalizedEight
)
for module in "${modules[@]}"; do
  "${lean_cmd[@]}" -o "$build_dir/$module.olean" "$module.lean"
done
