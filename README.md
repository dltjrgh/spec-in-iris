# CPS specifications in Iris

This project fixes a minimal continuation-passing specification semantics in
Iris and proves that the require/ensure embedding preserves the meaning of an
ordinary weakest-precondition triple.

## Reproducible environment

The checked-in opam metadata fixes Rocq 9.0.0 and
coq-iris.dev.2025-07-17.3.adf6beba. The generated
spec-in-iris.opam.locked additionally fixes all transitive dependencies.

Create a repository-local switch and install the locked dependency graph:

    opam switch create . ocaml-base-compiler.4.14.2 --no-install
    opam repository add --switch=. coq-released https://coq.inria.fr/opam/released
    opam repository add --switch=. iris-dev https://gitlab.mpi-sws.org/iris/opam.git
    opam exec --switch=. -- make builddep

Build with the tools from that switch:

    opam exec --switch=. -- make

The hand-written Makefile generates _CoqProject and Makefile.coq; both are
ignored build artifacts.
