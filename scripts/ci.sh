#!/usr/bin/env bash
set -euo pipefail

scripts/check_sources.sh
dune build @all @runtest @install @opam
dune promote
git diff --exit-code
opam lint rocq-spec-in-iris.opam
