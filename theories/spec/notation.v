(** Surface syntax for specifications and specification judgments.

The reserved keywords are [SPEC], [END], [JUDGMENT], [require], [ensure],
[use], and [satisfies]. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris.spec Require Export proofmode.
From spec_in_iris.prelude Require Import options.


Declare Custom Entry spec.

Notation "'SPEC' s 'END'" := s
  (s custom spec at level 99).

(* The shared level lets Rocq factor the two [require] prefixes at [:] or [;]. *)
Notation "'require' P ';' S" :=
  (spec_require P%I S)
  (in custom spec at level 90,
   P constr at level 99,
   S custom spec at level 90,
   right associativity).

Notation "'require' x ':' X ',' P ';' S" :=
  (spec_exists
     (λ x : X,
        spec_require P%I S))
  (in custom spec at level 90,
   x constr at level 99 as name,
   X constr at level 200,
   P constr at level 200,
   S custom spec at level 90,
   right associativity).

Notation "'ensure' v ',' Q" :=
  (spec_ensure (λ v, Q)%I)
  (in custom spec at level 90,
   v ident,
   Q constr at level 200).

Notation "'if' b 'then' S1 'else' S2" :=
  (spec_if b S1 S2)
  (in custom spec at level 80,
   b constr at level 200,
   S1 custom spec at level 90,
   S2 custom spec at level 90).

Notation "'use' S" := S
  (in custom spec at level 1,
   S constr at level 200).

Declare Custom Entry spec_judgment.

Notation "'JUDGMENT' j 'END'" := j
  (j custom spec_judgment at level 99).

(* Both rules must share a level so that the LL(1) parser can distinguish an
   arbitrary expression from the leading [{] of a Hoare judgment. *)
#[warnings="-level-0-notation-not-closed"]
Notation "e '@' st ';' E 'satisfies' s" :=
  (has_spec st E e s)
  (in custom spec_judgment at level 0,
   e constr at level 200,
   st constr at level 200,
   E constr at level 200,
   s custom spec at level 99).

Notation "'{' P '}' e '@' st ';' E '{' v ',' Q '}'" :=
  (has_spec st E e
     (spec_require P%I
        (spec_ensure (λ v, Q)%I)))
  (in custom spec_judgment at level 0,
   P constr at level 200,
   e constr at level 200,
   st constr at level 200,
   E constr at level 9,
   v ident,
   Q constr at level 200).
