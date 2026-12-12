#!/usr/bin/env bash
# Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
# Requires git, bash, elan and Python 3. Run from a short path.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
sha=0a7d702ba75db81ba09de7600adeefcd637588c1
ml=d13f23b723b8a846827a245b89c10fc7d3f11612
stage=${1:-core}
tmp=${BETA_BUILD:-$(mktemp -d)}
mkdir -p "$tmp"
tmp=$(cd "$tmp" && pwd)
echo "Build directory $tmp"
cd "$tmp"
if [ ! -d upstream/.git ]; then
  git init -q upstream
  git -C upstream remote add origin https://github.com/openai/math.git
  git -C upstream fetch --depth=1 --filter=blob:none origin "$sha"
  git -C upstream sparse-checkout init --no-cone
  git -C upstream sparse-checkout set --no-cone '/lean/OAI/NumberTheory/Transcendence/' '/lean/OAI/NumberTheory/Approximation/Weak.lean'
  git -C upstream checkout --detach "$sha"
fi
if [ ! -d ml/.git ]; then
  git clone -q --depth 1 --branch v4.34.1 https://github.com/leanprover-community/mathlib4.git ml
fi
test "$(git -C upstream rev-parse HEAD)" = "$sha"
test "$(git -C ml rev-parse HEAD)" = "$ml"
cd ml
targets=$(python3 "$here/verify.py" "$stage" "$tmp/upstream" --plan)
# Only module names are returned by --plan.
read -r -a modules <<< "$targets"
lake exe cache get "${modules[@]}"
lake env python3 "$here/verify.py" "$stage" "$tmp/upstream" --out "$tmp/oleans"
