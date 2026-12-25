#!/usr/bin/env bash
# PHIL-SURFACE-GRAMMAR-CORR-001: check the real production return boundary.
set -euo pipefail

test "$(ghc --numeric-version)" = 9.6.7
head_sha=$(git rev-parse --verify HEAD)
test "${GITHUB_SHA:-$head_sha}" = "$head_sha"
printf 'Production pilot source SHA: %s\n' "$head_sha"
kernel=SurfaceGrammarPrimitiveGenericKindPilotKernel.hs
test_main=test/Phase1GrammarV1PrimitiveGenericKindPilotMain.hs
cmp "generated/$kernel" "src/$kernel"
sha256sum "src/$kernel" "generated/$kernel" \
  src/SurfaceGrammarRecognizerKernel.hs src/Phil/Surface/GrammarV1/Parser.hs \
  src/Phil/Surface/GrammarV1/ReferenceToken.hs "$test_main" phil-core.cabal

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/real-obj" "$work/refusal-obj"
# Force home-module compilation from the tracked production source tree.
cabal exec -- ghc --make -Wall -Werror -fforce-recomp -i -isrc \
  -outputdir "$work/real-obj" "$test_main" -o "$work/real"
"$work/real"

# An independent build using the exact same source bytes except for the
# pilot checker body. The genuine recognizer and parser stay untouched.
cp -a src "$work/refusal-src"
python3 - "$work/refusal-src" "$kernel" <<'PY'
from pathlib import Path
import sys

original = Path("src")
copy = Path(sys.argv[1])
relative = Path(sys.argv[2])
checker = copy / relative
data = checker.read_bytes()
marker = b"pilot_check tokens carrier =\n"
assert data.count(marker) == 1
prefix, body = data.split(marker)
assert body.startswith(b"  case carrier of {\n")
assert body.endswith(b"}\n\n")
checker.write_bytes(prefix + b"pilot_check _ _ = Prelude.False\n")

def inventory(root):
    return {p.relative_to(root): p.read_bytes()
            for p in root.rglob("*") if p.is_file()}
before, after = inventory(original), inventory(copy)
assert before.keys() == after.keys()
assert {p for p in before if before[p] != after[p]} == {relative}
assert after[relative] == prefix + b"pilot_check _ _ = Prelude.False\n"
PY
sha256sum "$work/refusal-src/$kernel" \
  "$work/refusal-src/SurfaceGrammarRecognizerKernel.hs" \
  "$work/refusal-src/Phil/Surface/GrammarV1/Parser.hs"
cmp src/SurfaceGrammarRecognizerKernel.hs "$work/refusal-src/SurfaceGrammarRecognizerKernel.hs"
cmp src/Phil/Surface/GrammarV1/Parser.hs "$work/refusal-src/Phil/Surface/GrammarV1/Parser.hs"
cabal exec -- ghc --make -Wall -Werror -fforce-recomp -i "-i$work/refusal-src" \
  -outputdir "$work/refusal-obj" "$test_main" -o "$work/refusal"
"$work/refusal" --refuse
cmp "generated/$kernel" "src/$kernel"
git diff --exit-code -- src generated "$test_main"
