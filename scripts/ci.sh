#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

scripts/check_sources.sh
dune build @all @runtest @install @opam
opam lint rocq-spec-in-iris.opam
