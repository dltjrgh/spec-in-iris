From iris.base_logic.lib Require Import invariants.
From iris.heap_lang Require Import
  lang proofmode notation par.
From iris.program_logic Require Import atomic.
From spec_in_iris Require Import
  spec_core
  spec_atomic
  spec_judgment
  spec_tactics
  heap_cas_faa_atomic_example.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec_dsl.
Local Open Scope bi_scope.

Section heap_cas_faa_shared_client.
  Context `{!heapGS Σ}.

  Definition shared_counter
      (N : namespace)
      (l : loc) : iProp Σ :=
    inv N (∃ n : Z, l ↦ #n).

  Lemma shared_counter_alloc
      (N : namespace)
      (l : loc)
      (n : Z) :
    ⊢ l ↦ #n ={⊤}=∗ shared_counter N l.
  Proof.
    iIntros "Hl".
    iMod
      (inv_alloc
         N ⊤
         (∃ n : Z, l ↦ #n)%I
         with "[Hl]")
      as "#Hcounter".
    - iNext.
      iExists n.
      iExact "Hl".
    - iExact "Hcounter".
  Qed.

  Lemma wp_heap_cas_faa_shared
      (N : namespace)
      (l : loc)
      (k : Z) :
    shared_counter N l
    ⊢
    □ WP heap_cas_faa #l #k
        {{ r,
           ∃ n : Z,
             ⌜r = #n⌝ }}.
  Proof.
    iIntros "#Hcounter".
    iIntros "!>".

    iApplySpec
      (heap_cas_faa_atomic_judgment ∅ l k).

    simpl.
    iAuIntro.

    iInv "Hcounter" as (n) ">Hl".

    iAaccIntro with "Hl".
    - iIntros "Hl !>".
      iSplitL "Hl".
      + iNext.
        iExists n.
        iExact "Hl".
      + done.
    - iIntros "Hl !>".
      iSplitL "Hl".
      + iNext.
        iExists (n + k)%Z.
        iExact "Hl".
      + iExists n.
        done.
  Qed.
End heap_cas_faa_shared_client.

Definition heap_cas_faa_clientN : namespace :=
  nroot .@ "heap_cas_faa_client".

Definition heap_cas_faa_parallel_client : heap_lang.val :=
  λ: "x",
    let: "l" := ref "x" in
    heap_cas_faa "l" #1
    |||
    heap_cas_faa "l" #1.

Section heap_cas_faa_parallel_client.
  Context `{!heapGS Σ}.

  Lemma wp_heap_cas_faa_parallel_client
      `{!spawnG Σ}
      (x : Z) :
    ⊢ WP heap_cas_faa_parallel_client #x
        {{ _, True }}.
  Proof.
    rewrite /heap_cas_faa_parallel_client.
    wp_lam.
    wp_alloc l as "Hl".

    iMod
      (shared_counter_alloc
         heap_cas_faa_clientN l x
         with "Hl")
      as "#Hcounter".

    iPoseProof
      (wp_heap_cas_faa_shared
         heap_cas_faa_clientN l 1
         with "Hcounter")
      as "#Hcall".

    wp_smart_apply wp_par.
    - rewrite spec_structural.has_spec_ensure_iff.
      iExact "Hcall".
    - rewrite spec_structural.has_spec_ensure_iff.
      iExact "Hcall".
    - iIntros (v1 v2) "_ !>".
      done.
  Qed.
End heap_cas_faa_parallel_client.

Print Assumptions shared_counter_alloc.
Print Assumptions wp_heap_cas_faa_shared.
Print Assumptions wp_heap_cas_faa_parallel_client.
