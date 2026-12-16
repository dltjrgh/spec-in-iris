#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

sources="$(
  find theories examples tests -type f -name '*.v' -print | LC_ALL=C sort
)"
if [[ -z "$sources" ]]; then
  printf 'ERROR: no source files found.\n' >&2
  exit 1
fi

status=0
while IFS= read -r source; do
  if grep -nH -E \
      '(^|[^[:alnum:]_])(Admitted|admit|Abort|give_up)([^[:alnum:]_]|$)' \
      "$source"; then
    status=1
  fi
  if grep -nH -E \
      '^[[:space:]]*(Axiom|Conjecture|Parameter)[[:space:]]' \
      "$source"; then
    status=1
  fi
  if [[ "$source" != theories/prelude/options.v ]] &&
     ! grep -Fq \
       'From spec_in_iris.prelude Require Import options.' \
       "$source"; then
    printf 'ERROR: %s does not import project options.\n' "$source" >&2
    status=1
  fi
done <<< "$sources"

if (( status != 0 )); then
  printf 'ERROR: project source policy check failed.\n' >&2
  exit "$status"
fi
