#!/usr/bin/env bash
# Offline controls against an actual synthetic PR merge, including shallow clones.
set -euo pipefail

guard="$(cd "$(dirname "$0")" && pwd)/check-steve-provider-diff.sh"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export HOME="$tmp" GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
git init -q --template= -b main "$tmp/source"
cd "$tmp/source"
git config user.name Fixture
git config user.email fixture@example.invalid

expect() {
  local expected=$1 status=0
  shift
  "$@" > "$tmp/log" 2>&1 || status=$?
  if (( status != expected )); then
    cat "$tmp/log" >&2
    echo "Expected $expected, got $status for $*" >&2
    exit 1
  fi
}

mkdir -p src/Phil/Surface/Check
printf 'Steve\n' > src/Phil/Surface/Check.hs
git add .
git commit -qm base
base="$(git rev-parse HEAD)"
git switch -qc topic
printf 'ordinary\n' > src/Phil/Surface/Check.hs
printf 'Steve Upload\n' > unrelated
git add .
git commit -qm clean
git switch -q main
git merge -q --no-ff topic -m 'Synthetic PR merge'
git clone -q --depth=2 "file://$tmp/source" "$tmp/adequate"
git clone -q --depth=1 "file://$tmp/source" "$tmp/shallow"
(cd "$tmp/adequate" && expect 0 bash "$guard" "$base")
(
  cd "$tmp/shallow"
  # Fetching the base object alone leaves the merge shallow, as in the incident.
  git fetch -q origin "$base"
  git cat-file -e "$base^{commit}"
  expect 1 git merge-base HEAD "$base"
  expect 1 bash "$guard" "$base"
  grep -Fq 'Cannot establish the PR base' "$tmp/log"
)
expect 1 bash "$guard" HEAD
expect 0 bash "$guard" "$(git rev-parse HEAD)"

# Inject failures independently of the ancestry check, with no matching output.
mkdir "$tmp/bin"
cat > "$tmp/bin/git" <<'STUB'
#!/usr/bin/env bash
if [[ $1 == diff ]]; then exit 128; fi
exec "$REAL_GIT" "$@"
STUB
printf '#!/usr/bin/env bash\nexit 2\n' > "$tmp/bin/grep"
chmod +x "$tmp/bin/git" "$tmp/bin/grep"
export REAL_GIT="$(command -v git)"
expect 128 env PATH="$tmp/bin:$PATH" bash "$guard" "$base"
rm "$tmp/bin/git"
expect 2 env PATH="$tmp/bin:$PATH" bash "$guard" "$base"

for path in Check/Types.hs Check/Engine.hs Check.hs Parser.hs; do
  previous="$(git rev-parse HEAD)"
  case "$path" in
    Check/Types.hs) line='Steve' ;;
    Check/Engine.hs) line='+Upload' ;;
    Check.hs) line='provider = Steve' ;;
    Parser.hs) line='p = Upload' ;;
  esac
  printf '%s\n' "$line" >> "src/Phil/Surface/$path"
  git add .
  git commit -qm "$path"
  expect 1 bash "$guard" "$previous"
  grep -Fq 'must not add witness identity' "$tmp/log"
done
echo 'Steve provider diff controls passed'
