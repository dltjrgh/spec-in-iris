(** Correspondence between Iris internal Texan triples and persistent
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

  Lemma persistent_has_spec_require_ensure_to_texan_triple
      s E e P Q
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊢
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I.
  Proof.
    rewrite persistent_has_spec_require_ensure.
    iIntros "#Hwp".
    iModIntro.
    iIntros (Φ) "HP HΦ".
    iApply (wp_step_fupd s E E e
      (∀ v, Q v -∗ Φ v)%I with "[$HΦ //]"); first done.
    iApply (wp_wand with "(Hwp HP)").
    iIntros (v) "HQ HΦ".
    iApply ("HΦ" with "HQ").
  Qed.

  Lemma persistent_has_spec_require_ensure_texan
      s E e P Q
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊣⊢
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I.
  Proof.
    iSplit.
    - iApply persistent_has_spec_require_ensure_to_texan_triple.
    - iApply texan_triple_to_persistent_has_spec_require_ensure.
  Qed.
End texan.

Section texan_family.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma texan_triple_family_to_persistent_has_spec_exists_require_ensure
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    (∀ x : X,
       ({{{ A x }}} e @ s; E {{{ v, RET v; Q x v }}})%I)%I
    ⊢
    persistent_has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x)))).
  Proof.
    rewrite persistent_has_spec_exists.
    iIntros "H" (x).
    iApply texan_triple_to_persistent_has_spec_require_ensure.
    iApply ("H" $! x).
  Qed.

  Lemma persistent_has_spec_exists_require_ensure_to_texan_triple_family
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ)
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊢
    (∀ x : X,
       ({{{ A x }}} e @ s; E {{{ v, RET v; Q x v }}})%I)%I.
  Proof.
    rewrite persistent_has_spec_exists.
    iIntros "H" (x).
    iApply
      (persistent_has_spec_require_ensure_to_texan_triple
         s E e (A x) (Q x) He).
    iApply ("H" $! x).
  Qed.

  Lemma persistent_has_spec_exists_require_ensure_texan_family
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ)
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊣⊢
    (∀ x : X,
       ({{{ A x }}} e @ s; E {{{ v, RET v; Q x v }}})%I)%I.
  Proof.
    iSplit.
    - iApply
        (persistent_has_spec_exists_require_ensure_to_texan_triple_family
           s E e A Q He).
    - iApply
        texan_triple_family_to_persistent_has_spec_exists_require_ensure.
  Qed.
End texan_family.
