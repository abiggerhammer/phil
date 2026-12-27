#!/usr/bin/env bash
# Compare the checked-out PR merge against its event base, even if main has moved.
set -euo pipefail
export LC_ALL=C

base="$1"
if [[ ! $base =~ ^[0-9a-f]{40}$ ]] || ! git merge-base --is-ancestor "$base" HEAD; then
  echo 'Cannot establish the PR base as an ancestor of the tested commit' >&2
  exit 1
fi

diff_file="$(mktemp)"
trap 'rm -f -- "$diff_file"' EXIT

# Keep Git outside the conditional. A failed comparison must stop the step.
git diff --no-ext-diff --no-textconv --no-color --no-renames --text --unified=0 \
  "$base" HEAD -- \
  src/Phil/Surface/Check/Types.hs \
  src/Phil/Surface/Check/Engine.hs \
  src/Phil/Surface/Check.hs \
  src/Phil/Surface/Parser.hs > "$diff_file"

# Neither witness name occurs in the four fixed paths. Check every addition,
# including identities in column one and lines beginning with a literal plus.
if grep -aE '^\+.*(Steve|Upload)' "$diff_file" > /dev/null; then
  echo 'generic provider-source repair must not add witness identity dispatch' >&2
  exit 1
else
  status=$?
  # Only grep's no-match status means the comparison was clean.
  if (( status != 1 )); then
    echo "Could not inspect the production diff (grep status $status)" >&2
    exit "$status"
  fi
fi
