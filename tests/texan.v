(** Regression tests for the Iris Texan bridge. *)
From iris.heap_lang Require Import lang notation proofmode.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import persistent spec texan.
From spec_in_iris.prelude Require Import options.


Section texan.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Implicit Types P : iProp Σ.
  Implicit Types Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Lemma texan_triple_shape_smoke
      s E e P Q :
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I
    ⊣⊢
    (□ ∀ Φ,
        P -∗
        ▷ (∀ v, Q v -∗ Φ v) -∗
        WP e @ s; E {{ Φ }})%I.
  Proof. done. Qed.

  Lemma texan_triple_to_persistent_has_spec_smoke
      s E e P Q :
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I
    ⊢
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q)).
  Proof.
    apply texan_triple_to_persistent_has_spec_require_ensure.
  Qed.

  Lemma texan_triple_to_persistent_has_spec_of_val_smoke
      s E (v : val Λ) P Q :
    ({{{ P }}}
       (of_val v) @ s; E
     {{{ r, RET r; Q r }}})%I
    ⊢
    persistent_has_spec s E (of_val v)
      (spec_require P (spec_ensure Q)).
  Proof.
    apply texan_triple_to_persistent_has_spec_require_ensure.
  Qed.

  Lemma persistent_has_spec_to_texan_triple_smoke
      s E e P Q
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊢
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I.
  Proof.
    apply persistent_has_spec_require_ensure_to_texan_triple.
    exact He.
  Qed.

  Lemma persistent_has_spec_texan_triple_smoke
      s E e P Q
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊣⊢
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I.
  Proof.
    apply persistent_has_spec_require_ensure_texan.
    exact He.
  Qed.
End texan.

Section heap_lang_texan.
  Context `{!heapGS Σ}.
  Implicit Types P : iProp Σ.
  Implicit Types Q : heap_lang.val → iProp Σ.

  Lemma persistent_has_spec_texan_triple_heap_lang_smoke
      P Q :
    persistent_has_spec NotStuck ⊤
      (((λ: "x", "x") #())%E)
      (spec_require P (spec_ensure Q))
    ⊣⊢
    ({{{ P }}}
       (((λ: "x", "x") #())%E) @ NotStuck; ⊤
     {{{ v, RET v; Q v }}})%I.
  Proof.
    apply persistent_has_spec_require_ensure_texan.
    done.
  Qed.
End heap_lang_texan.
