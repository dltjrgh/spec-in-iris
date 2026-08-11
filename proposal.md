# Specifications in Iris

**Practical Work Proposal**

**Supervisor:** [Max Vistrup](https://plf.inf.ethz.ch/people/person-detail.html?persid=317592)

## Abstract

The Hoare triple `{ P } e { v. Q(v) }` is used to say that if `P` is satisfied, then the output `v` of `e` will satisfy `Q(v)`. The pair of the precondition `P` and the post-condition `Q` is understood as a *specification*, and the Hoare triple states that `e` adheres to this specification.

One widely used implementation of separation logic and Hoare logic is [Iris](https://iris-project.org/). In Iris, we *define* the Hoare triple (approximately) as follows:

```
{ P } e { v. Q(v) } := P -∗ WP e {{ v. Q v }}
```

where “WP” is the so called *weakest precondition* connective. We think of `-*` (“magic wand”) as an implication, and `WP e {{ v. Q v }}` as saying “the output `v` of `e` will satisfy `Q(v)`”. Thus, the formula reads “if `P` is satisfied, the output `v` of `e` will satisfy `Q(v)`”, exactly as we expect of Hoare triples.

We think of `{ P } e { v. Q(v) }` as a *specification* for `e`. If we want to separate the specification from the program, we could consider packaging up the precondition `P` and postcondition `Q` as a pair. However, the set of specifications we can encode that way is unfortunately a bit restricted. What if you want some kind of dependency between the precondition `P` and the post-condition `Q(v)`? For instance, if `P` was `∃ x. A(x)`, you could not access `x` in `Q`. Currently, you can state such a specification only as a family of specifications: `∀ x. { A(x) } e { v. Q(v) }`. While it is possible to package that up as an explicit object independent of `e`, it gets awkward. We’d like to have a robust theory of specifications as independent objects which is general enough to accommodate this in a single specification.

It is the goal of this project to work out a theory of specifications and implement it so that it is convenient to use. Specifications will be defined according to a continuation passing style:

```
Record spec := Spec { spec_predicate :> (val → iProp) → iProp }.
```

```
(* Expression [e] satisfies spec [s] *)
Definition has_spec (e : expr) (s : spec) : iProp :=
  ∀ Φ, s Φ -∗ WP e Φ.
```

On top of this, the project will define a “specification language” which can allow one to write specification in a style that is familiar from some verifiers. The two main operations are `require P` which says that the specifications requires `P` to be satisfied and `ensure Q` which says that the specification will ensure `Q(v)` is satisfied. In particular,

```
{ P } e { v. Q(v) } <-> has_spec e (require P; ensure Q)
```

But we can express more complicated specifications too, such as specifications that involve branching:

```
require ...;
require ...;
if ... { require ...; ensure ... } else { require ...; ensure ... }
```

Specifications can thus be “programmed”.

## Goals

- Define specifications (see above).
- Define `{ ... } ... { ... }`-style specifications and associated syntactic sugar.
- Define tactics to apply `has_spec` assumptions (ideally without ever seeing the Φ).
- Reformulate basic Iris proof-rules in the new language of specifications.
- Define a domain-specific language for writing specifications.
- Apply this theory to various small examples.

## Optional goals

- Connect the theory to logically atomic specifications.

## Required and Optional Skills

The student should be familiar with Rocq and basic programming language theory, such as is taught in the course FFPL.

## Further Reading

[Iris from the ground up](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf) provides a theoretical introduction to Iris. Less technical tutorials can be found on [the Iris website](https://iris-project.org/#learning).
