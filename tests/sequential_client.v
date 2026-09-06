(** Regression tests for the abstract sequential client and its public contracts. *)
From iris.heap_lang Require Import lang notation proofmode.
From spec_in_iris Require Import has_spec persistent proofmode spec texan.
From spec_in_iris.examples Require Import sequential_client.
From spec_in_iris.prelude Require Import options.

Section counter_specs.
  Context {Σ : gFunctors}.

  Lemma counter_step_spec_expands
      (I : Z → iProp Σ) :
    counter_step_spec I =
    spec_exists
      (λ n : Z,
         spec_require (I n)
           (spec_ensure (λ v, (⌜v = #n⌝ ∗ I (n + 1)%Z)%I))).
  Proof. reflexivity. Qed.

  Lemma counter_twice_spec_expands
      (I : Z → iProp Σ) :
    counter_twice_spec I =
    spec_exists
      (λ n : Z,
         spec_require (I n)
           (spec_ensure
              (λ r, (⌜r = (#n, #(n + 1))%V⌝ ∗ I (n + 2)%Z)%I))).
  Proof. reflexivity. Qed.

  Lemma counter_specs_mono_smoke
      (I : Z → iProp Σ) :
    SpecMono (counter_step_spec I) ∧
    SpecMono (counter_twice_spec I).
  Proof.
    rewrite /counter_step_spec /counter_twice_spec.
    split; apply _.
  Qed.
End counter_specs.

Section sequential_client_tests.
  Context `{!heapGS Σ}.

  Lemma call_twice_correct_smoke
      (f : val)
      (I : Z → iProp Σ) :
    persistent_has_spec NotStuck ⊤ (f #())%E
      (counter_step_spec I)
    ⊢
    persistent_has_spec NotStuck ⊤ (call_twice f)%E
      (counter_twice_spec I).
  Proof. apply call_twice_correct. Qed.

  Lemma call_twice_frame_smoke
      (f : val)
      (I : Z → iProp Σ)
      (n : Z)
      (R : iProp Σ) :
    persistent_has_spec NotStuck ⊤ (f #())%E
      (counter_step_spec I)
    ⊢ I n -∗ R -∗
      WP (call_twice f)%E
        {{ r,
            (⌜r = (#n, #(n + 1))%V⌝ ∗ I (n + 2)%Z) ∗ R }}.
  Proof.
    iIntros "#Hstep HI HR".
    iPoseProof (call_twice_correct with "Hstep") as "Htwice".
    iEval (rewrite /counter_twice_spec
      persistent_has_spec_exists_require_ensure) in "Htwice".
    iPoseProof ("Htwice" $! n with "HI") as "Hwp".
    iApply (wp_wand with "Hwp").
    iIntros (r) "HQ".
    iFrame.
  Qed.

  Lemma call_twice_texan_family_smoke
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
  Proof. apply call_twice_from_texan. Qed.

  Lemma call_twice_iApplySpec_smoke
      (f : val)
      (I : Z → iProp Σ)
      (n : Z) :
    persistent_has_spec NotStuck ⊤ (f #())%E
      (counter_step_spec I)
    ⊢ I n -∗
      WP (call_twice f)%E
        {{ r, ⌜r = (#n, #(n + 1))%V⌝ ∗ I (n + 2)%Z }}.
  Proof.
    iIntros "#Hstep HI".
    iPoseProof (call_twice_correct with "Hstep") as "Htwice".
    iPoseProof (into_has_spec with "Htwice") as "Hraw".
    iEval (rewrite /counter_twice_spec) in "Hraw".
    iApplySpec ("Hraw" $! n with "HI").
  Qed.
End sequential_client_tests.

Section heap_counter_tests.
  Context `{!heapGS Σ}.

  Lemma heap_counter_step_correct_smoke (l : loc) :
    ⊢ persistent_has_spec NotStuck ⊤
        ((heap_counter_step l) #())%E
        (counter_step_spec (λ n : Z, l ↦ #n)).
  Proof. apply heap_counter_step_correct. Qed.

  Lemma call_twice_heap_counter_frame_smoke
      (l k : loc)
      (n : Z)
      (w : val) :
    l ↦ #n ∗ k ↦ w
    ⊢ WP (call_twice (heap_counter_step l))%E
        {{ r,
            ⌜r = (#n, #(n + 1))%V⌝ ∗
            (l ↦ #(n + 2) ∗ k ↦ w) }}.
  Proof.
    iIntros "[Hl Hk]".
    iPoseProof (call_twice_heap_counter_correct l) as "Htwice".
    iEval (rewrite /counter_twice_spec
      persistent_has_spec_exists_require_ensure) in "Htwice".
    iPoseProof ("Htwice" $! n with "Hl") as "Hwp".
    iApply (wp_wand with "Hwp").
    iIntros (r) "[%Hr Hl]".
    iFrame.
    done.
  Qed.

  Lemma call_twice_allocated_smoke (n : Z) :
    ⊢ WP
        (let: "l" := ref #n in
           call_twice
             (λ: <>,
                let: "old" := ! "l" in
                "l" <- "old" + #1;;
                "old"))%E
        {{ r,
            ∃ l : loc,
              ⌜r = (#n, #(n + 1))%V⌝ ∗
              l ↦ #(n + 2) }}.
  Proof.
    wp_alloc l as "Hl".
    wp_let.
    wp_closure.
    iPoseProof (call_twice_heap_counter_correct l) as "Htwice".
    iEval (rewrite /counter_twice_spec
      persistent_has_spec_exists_require_ensure) in "Htwice".
    iPoseProof ("Htwice" $! n with "Hl") as "Hwp".
    iApply (wp_wand with "Hwp").
    iIntros (r) "HQ".
    iExists l.
    iExact "HQ".
  Qed.
End heap_counter_tests.
