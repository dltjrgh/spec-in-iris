From iris.base_logic.lib Require Import invariants ghost_var.
From iris.heap_lang Require Import
  lang proofmode notation par.
From iris.program_logic Require Import atomic.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris Require Import heap_cas_faa_atomic_example.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec.notation.
Local Open Scope bi_scope.

Definition completed_count (b : bool) : Z :=
  if b then 1 else 0.

Section heap_cas_faa_counted.
  Context `{!heapGS Σ, !ghost_varG Σ bool}.

  Definition counted_counter_inv
      (x : Z)
      (l : loc)
      (γ1 γ2 : gname) : iProp Σ :=
    ∃ (n : Z) (b1 b2 : bool),
      l ↦ #n ∗
      ghost_var γ1 (1 / 2) b1 ∗
      ghost_var γ2 (1 / 2) b2 ∗
      ⌜(n =
        x +
        completed_count b1 +
        completed_count b2)%Z⌝.

  Definition counted_counter
      (N : namespace)
      (x : Z)
      (l : loc)
      (γ1 γ2 : gname) : iProp Σ :=
    inv N (counted_counter_inv x l γ1 γ2).

  Definition call_pending
      (γ : gname) : iProp Σ :=
    ghost_var γ (1 / 2) false.

  Definition call_done
      (γ : gname) : iProp Σ :=
    ghost_var γ (1 / 2) true.

  Lemma counted_counter_alloc
      (N : namespace)
      (l : loc)
      (x : Z) :
    ⊢ l ↦ #x ={⊤}=∗
    ∃ γ1 γ2,
      counted_counter N x l γ1 γ2 ∗
      call_pending γ1 ∗
      call_pending γ2.
  Proof.
    iIntros "Hl".
    iMod (ghost_var_alloc false) as (γ1) "Hγ1".
    iMod (ghost_var_alloc false) as (γ2) "Hγ2".

    iDestruct "Hγ1" as "[Hγ1inv Hγ1pending]".
    iDestruct "Hγ2" as "[Hγ2inv Hγ2pending]".

    iMod
      (inv_alloc
         N ⊤
         (counted_counter_inv x l γ1 γ2)
         with "[Hl Hγ1inv Hγ2inv]")
      as "#Hcounter".
    - iNext.
      iExists x, false, false.
      iFrame.
      iPureIntro.
      rewrite /completed_count.
      lia.
    - iExists γ1, γ2.
      rewrite /call_pending.
      iModIntro.
      iFrame "Hcounter Hγ1pending Hγ2pending".
  Qed.

  Lemma wp_heap_cas_faa_counted_left
      (N : namespace)
      (x : Z)
      (l : loc)
      (γ1 γ2 : gname) :
    ⊢ counted_counter N x l γ1 γ2 -∗
    call_pending γ1 -∗
    WP heap_cas_faa #l #1
      {{ _, call_done γ1 }}.
  Proof.
    iIntros "#Hcounter Hpending".

    iApplySpec
      (heap_cas_faa_atomic_judgment ∅ l 1).

    simpl.
    iAuIntro.

    iInv "Hcounter" as
      (n b1 b2)
      ">(Hl & Hγ1inv & Hγ2inv & %Hcount)".

    iAaccIntro with "Hl".
    - iIntros "Hl !>".
      iSplitL "Hl Hγ1inv Hγ2inv".
      + iNext.
        iExists n, b1, b2.
        iFrame.
        done.
      + iExact "Hpending".
    - iIntros "Hl".
      iDestruct
        (ghost_var_agree with "Hpending Hγ1inv")
        as %Hagree.
      subst b1.
      iMod
        (ghost_var_update_halves
           true with "Hpending Hγ1inv")
        as "[Hdone Hγ1inv]".
      iModIntro.
      iSplitL "Hl Hγ1inv Hγ2inv".
      + iNext.
        iExists (n + 1)%Z, true, b2.
        iFrame.
        iPureIntro.
        change
          (n = x + 0 + completed_count b2)%Z
          in Hcount.
        change
          (n + 1 = x + 1 + completed_count b2)%Z.
        lia.
      + iExact "Hdone".
  Qed.

  Lemma wp_heap_cas_faa_counted_right
      (N : namespace)
      (x : Z)
      (l : loc)
      (γ1 γ2 : gname) :
    ⊢ counted_counter N x l γ1 γ2 -∗
    call_pending γ2 -∗
    WP heap_cas_faa #l #1
      {{ _, call_done γ2 }}.
  Proof.
    iIntros "#Hcounter Hpending".

    iApplySpec
      (heap_cas_faa_atomic_judgment ∅ l 1).

    simpl.
    iAuIntro.

    iInv "Hcounter" as
      (n b1 b2)
      ">(Hl & Hγ1inv & Hγ2inv & %Hcount)".

    iAaccIntro with "Hl".
    - iIntros "Hl !>".
      iSplitL "Hl Hγ1inv Hγ2inv".
      + iNext.
        iExists n, b1, b2.
        iFrame.
        done.
      + iExact "Hpending".
    - iIntros "Hl".
      iDestruct
        (ghost_var_agree with "Hpending Hγ2inv")
        as %Hagree.
      subst b2.
      iMod
        (ghost_var_update_halves
           true with "Hpending Hγ2inv")
        as "[Hdone Hγ2inv]".
      iModIntro.
      iSplitL "Hl Hγ1inv Hγ2inv".
      + iNext.
        iExists (n + 1)%Z, b1, true.
        iFrame.
        iPureIntro.
        change
          (n = x + completed_count b1 + 0)%Z
          in Hcount.
        change
          (n + 1 = x + completed_count b1 + 1)%Z.
        lia.
      + iExact "Hdone".
  Qed.
End heap_cas_faa_counted.

Definition heap_cas_faa_counted_clientN : namespace :=
  nroot .@ "heap_cas_faa_counted_client".

Definition heap_cas_faa_counted_client : heap_lang.val :=
  λ: "x",
    let: "l" := ref "x" in
    let: "_results" :=
      (heap_cas_faa "l" #1
       |||
       heap_cas_faa "l" #1) in
    !"l".

Section heap_cas_faa_counted_client.
  Context `{!heapGS Σ}.

  Lemma wp_heap_cas_faa_counted_client
      `{!ghost_varG Σ bool, !spawnG Σ}
      (x : Z) :
    ⊢ WP heap_cas_faa_counted_client #x
        {{ r,
           ⌜r = #(x + 2)⌝ }}.
  Proof.
    rewrite /heap_cas_faa_counted_client.
    wp_lam.
    wp_alloc l as "Hl".
    wp_let.

    iMod
      (counted_counter_alloc
         heap_cas_faa_counted_clientN l x
         with "Hl")
      as (γ1 γ2)
         "(#Hcounter & Hpending1 & Hpending2)".

    iPoseProof
      (wp_heap_cas_faa_counted_left
         with "Hcounter Hpending1")
      as "Hleft".
    iPoseProof
      (wp_heap_cas_faa_counted_right
         with "Hcounter Hpending2")
      as "Hright".

    wp_smart_apply (wp_par with "Hleft Hright").
    iIntros (v1 v2) "[Hdone1 Hdone2]".
    iNext.
    wp_pures.

    iInv "Hcounter" as
      (n b1 b2)
      ">(Hl & Hγ1inv & Hγ2inv & %Hcount)".

    iDestruct
      (ghost_var_agree with "Hdone1 Hγ1inv")
      as %Hagree1.
    subst b1.
    iDestruct
      (ghost_var_agree with "Hdone2 Hγ2inv")
      as %Hagree2.
    subst b2.

    have Hn : (n = x + 2)%Z.
    { change (n = x + 1 + 1)%Z in Hcount.
      lia. }
    clear Hcount.
    subst n.

    wp_load.
    iModIntro.
    iSplitL "Hl Hγ1inv Hγ2inv".
    - iNext.
      iExists (x + 2)%Z, true, true.
      iFrame "Hl Hγ1inv Hγ2inv".
      iPureIntro.
      rewrite /completed_count.
      lia.
    - done.
  Qed.
End heap_cas_faa_counted_client.

Print Assumptions counted_counter_alloc.
Print Assumptions wp_heap_cas_faa_counted_left.
Print Assumptions wp_heap_cas_faa_counted_right.
Print Assumptions wp_heap_cas_faa_counted_client.
