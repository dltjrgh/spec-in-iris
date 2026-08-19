From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris Require Import heap_increment_example.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec.notation.

Local Open Scope bi_scope.

Section heap_increment_surface_example.
  Context `{!heapGS Σ}.

  Definition heap_increment_surface_spec
      (l : loc) : @spec heap_lang Σ :=
    SPEC
      require n : Z, l ↦ #n;
      ensure r,
        ⌜r = #()⌝ ∗
        l ↦ #(n + 1)
    END.

  Lemma heap_increment_surface_spec_expands
      (l : loc) :
    heap_increment_surface_spec l
    =
    heap_increment_spec l.
  Proof.
    reflexivity.
  Qed.

  Lemma heap_increment_surface_judgment
      (st : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ JUDGMENT
         heap_increment l @ st; E satisfies
           use (heap_increment_surface_spec l)
       END.
  Proof.
    rewrite heap_increment_surface_spec_expands.
    exact (has_spec_heap_increment st E l).
  Qed.

  Lemma heap_increment_surface_hoare
      (st : stuckness)
      (E : coPset)
      (l : loc)
      (n : Z) :
    ⊢ JUDGMENT
         { l ↦ #n }
         heap_increment l @ st; E
         { r,
           ⌜r = #()⌝ ∗
           l ↦ #(n + 1) }
       END.
  Proof.
    iApplySpec
      (heap_increment_surface_judgment st E l $! n).
  Qed.

  Lemma wp_heap_increment_surface_client
      (st : stuckness)
      (E : coPset)
      (l : loc)
      (n : Z) :
    l ↦ #n
      ⊢
    WP heap_increment l @ st; E
      {{ r,
         ⌜r = #()⌝ ∗
         l ↦ #(n + 1) }}.
  Proof.
    iIntros "Hl".
    iApplySpec
      (heap_increment_surface_hoare
         st E l n with "Hl").
  Qed.
End heap_increment_surface_example.

Print Assumptions heap_increment_surface_spec_expands.
Print Assumptions heap_increment_surface_judgment.
Print Assumptions heap_increment_surface_hoare.
Print Assumptions wp_heap_increment_surface_client.
