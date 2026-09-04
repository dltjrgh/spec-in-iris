(** Correspondence from Iris internal Texan triples to persistent
    require–ensure specifications. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import persistent spec.
From spec_in_iris.prelude Require Import options.


Section texan.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Implicit Types P : iProp Σ.
  Implicit Types Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Lemma texan_triple_to_persistent_has_spec_require_ensure
      s E e P Q :
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I
    ⊢
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q)).
  Proof.
    rewrite persistent_has_spec_require_ensure.
    iIntros "#Htexan".
    iModIntro.
    iIntros "HP".
    iApply ("Htexan" $! Q with "HP").
    iNext.
    iIntros (v) "HQ".
    iExact "HQ".
  Qed.
End texan.
