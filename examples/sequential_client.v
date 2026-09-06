(** A sequential client verified from an abstract dependent callback contract. *)
From iris.heap_lang Require Import lang notation proofmode.
From spec_in_iris Require Import has_spec notation persistent spec texan.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.notation.

Definition call_twice : val :=
  λ: "f",
    let: "x" := "f" #() in
    let: "y" := "f" #() in
    ("x", "y").

Definition counter_step_spec
    {Σ : gFunctors}
    (I : Z → iProp Σ) : spec heap_lang Σ :=
  SPEC
    require n : Z, I n;
    ensure v, ⌜v = #n⌝ ∗ I (n + 1)%Z
  END.

Definition counter_twice_spec
    {Σ : gFunctors}
    (I : Z → iProp Σ) : spec heap_lang Σ :=
  SPEC
    require n : Z, I n;
    ensure r,
      ⌜r = (#n, #(n + 1))%V⌝ ∗ I (n + 2)%Z
  END.

Section sequential_client.
  Context `{!heapGS Σ}.

  Lemma call_twice_correct
      (f : val)
      (I : Z → iProp Σ) :
    persistent_has_spec NotStuck ⊤ (f #())%E
      (counter_step_spec I)
    ⊢
    persistent_has_spec NotStuck ⊤ (call_twice f)%E
      (counter_twice_spec I).
  Proof.
    iIntros "#Hstep".
    iEval (rewrite /counter_step_spec) in "Hstep".
    iPoseProof
      (persistent_has_spec_exists_require_ensure_to_texan_triple_family
         NotStuck ⊤ (f #())%E I
         (λ n v, (⌜v = #n⌝ ∗ I (n + 1)%Z)%I)
         with "Hstep") as "#Htex".

    rewrite /counter_twice_spec persistent_has_spec_exists_require_ensure.
    iIntros (n).
    iModIntro.
    iIntros "HI".
    rewrite /call_twice.
    wp_lam.

    wp_apply ("Htex" $! n with "HI").
    iIntros (v1) "[%Hv1 HI]".
    subst v1.
    wp_let.

    wp_apply ("Htex" $! (n + 1)%Z with "HI").
    iIntros (v2) "[%Hv2 HI]".
    subst v2.
    wp_pures.
    iEval (replace ((n + 1) + 1)%Z with (n + 2)%Z by lia) in "HI".
    iFrame.
    done.
  Qed.

  Lemma call_twice_from_texan
      (f : val)
      (I : Z → iProp Σ) :
    (∀ n : Z,
       ({{{ I n }}}
          (f #())%E @ NotStuck; ⊤
        {{{ v, RET v; ⌜v = #n⌝ ∗ I (n + 1)%Z }}})%I)%I
    ⊢
    (∀ n : Z,
       ({{{ I n }}}
          (call_twice f)%E @ NotStuck; ⊤
        {{{ r, RET r;
            ⌜r = (#n, #(n + 1))%V⌝ ∗ I (n + 2)%Z }}})%I)%I.
  Proof.
    iIntros "#Htex".
    iPoseProof
      (texan_triple_family_to_persistent_has_spec_exists_require_ensure
         NotStuck ⊤ (f #())%E I
         (λ n v, (⌜v = #n⌝ ∗ I (n + 1)%Z)%I)
         with "Htex") as "#Hstep".
    iPoseProof (call_twice_correct with "Hstep") as "#Htwice".
    iEval (rewrite /counter_twice_spec) in "Htwice".
    iApply
      (persistent_has_spec_exists_require_ensure_to_texan_triple_family
         with "Htwice").
  Qed.
End sequential_client.

Definition heap_counter_step (l : loc) : val :=
  λ: <>,
    let: "old" := ! #l in
    #l <- "old" + #1;;
    "old".

Section heap_counter.
  Context `{!heapGS Σ}.

  Lemma heap_counter_step_correct (l : loc) :
    ⊢ persistent_has_spec NotStuck ⊤
        ((heap_counter_step l) #())%E
        (counter_step_spec (λ n : Z, l ↦ #n)).
  Proof.
    rewrite /counter_step_spec persistent_has_spec_exists_require_ensure.
    iIntros (n).
    iModIntro.
    iIntros "Hl".
    rewrite /heap_counter_step.
    wp_lam.
    wp_load.
    wp_let.
    wp_op.
    wp_store.
    iFrame.
    done.
  Qed.

  Lemma call_twice_heap_counter_correct (l : loc) :
    ⊢ persistent_has_spec NotStuck ⊤
        (call_twice (heap_counter_step l))%E
        (counter_twice_spec (λ n : Z, l ↦ #n)).
  Proof.
    iApply call_twice_correct.
    iApply heap_counter_step_correct.
  Qed.
End heap_counter.
