(** Load, store, and increment specifications with their HeapLang clients. *)
From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris.prelude Require Import options.


Import spec_in_iris.spec.notation.

Section increment.
  Context `{!heapGS Σ}.

  Definition heap_load_spec
      (l : loc)
      (dq : dfrac) : spec heap_lang Σ :=
    spec_exists
      (λ v : val,
         spec_require (l ↦{dq} v)
           (spec_ensure
              (λ w, (⌜w = v⌝ ∗ l ↦{dq} v)%I))).

  Lemma has_spec_heap_load
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (dq : dfrac) :
    ⊢ has_spec s E
         (! #l)
         (heap_load_spec l dq).
  Proof.
    rewrite /heap_load_spec has_spec_exists.
    iIntros (v).

    rewrite has_spec_require_ensure.
    iIntros "Hl".

    wp_load.
    iFrame.
    done.
  Qed.

  Lemma wp_heap_load
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (dq : dfrac)
      (v : val) :
    l ↦{dq} v
      ⊢
    WP ! #l @ s; E
      {{ w,
         ⌜w = v⌝ ∗ l ↦{dq} v }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (has_spec_heap_load s E l dq)
      as "-#Hload".

    iSpecialize ("Hload" $! v).
    iSpecialize ("Hload" with "Hl").
    iExact "Hload".
  Qed.

  Lemma wp_heap_load_frame
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (dq : dfrac)
      (v : val)
      (R : iProp Σ) :
    l ↦{dq} v ∗ R
      ⊢
    WP ! #l @ s; E
      {{ w,
         (⌜w = v⌝ ∗ l ↦{dq} v) ∗ R }}.
  Proof.
    iIntros "Hpre".

    iPoseProof
      (has_spec_heap_load s E l dq)
      as "-#Hload".

    iSpecialize ("Hload" $! v).

    iPoseProof
      (has_spec_require_ensure_frame
         s E (! #l)
         (l ↦{dq} v)
         R
         (λ w, (⌜w = v⌝ ∗ l ↦{dq} v)%I)
         with "Hload")
      as "Hload".

    iSpecialize ("Hload" with "Hpre").
    iExact "Hload".
  Qed.



  Definition heap_store_spec
      (l : loc)
      (w : val) : spec heap_lang Σ :=
    spec_exists
      (λ old : val,
         spec_require (l ↦ old)
           (spec_ensure
              (λ r, (⌜r = #()⌝ ∗ l ↦ w)%I))).

  Lemma has_spec_heap_store
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (w : val) :
    ⊢ has_spec s E
         (#l <- w)
         (heap_store_spec l w).
  Proof.
    rewrite /heap_store_spec has_spec_exists.
    iIntros (old).

    rewrite has_spec_require_ensure.
    iIntros "Hl".

    wp_store.
    iFrame.
    done.
  Qed.

  Lemma wp_heap_store
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (old w : val) :
    l ↦ old
      ⊢
    WP (#l <- w) @ s; E
      {{ r,
         ⌜r = #()⌝ ∗ l ↦ w }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (has_spec_heap_store s E l w)
      as "-#Hstore".

    iSpecialize ("Hstore" $! old).
    iSpecialize ("Hstore" with "Hl").
    iExact "Hstore".
  Qed.



  Definition heap_add_one_spec
      (l : loc)
      (w : val) : spec heap_lang Σ :=
    spec_exists
      (λ n : Z,
         spec_require (⌜w = #n⌝)
           (spec_frame
              (l ↦ #n)
              (spec_ret #(n + 1)))).

  Lemma has_spec_heap_add_one
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (w : val) :
    ⊢ has_spec s E
         (w + #1)
         (heap_add_one_spec l w).
  Proof.
    rewrite /heap_add_one_spec has_spec_exists.
    iIntros (n).

    rewrite has_spec_require.
    iIntros "%Hw".
    subst w.

    iApply has_spec_frame.

    iStopProof.
    eapply has_spec_pure_ret.
    - typeclasses eauto.
    - done.
  Qed.

  Definition heap_increment_rhs
      (l : loc) : expr :=
    ! #l + #1.

  Definition heap_increment
      (l : loc) : expr :=
    #l <- heap_increment_rhs l.

  Definition heap_increment_rhs_spec
      (l : loc) : spec heap_lang Σ :=
    spec_bind
      (heap_load_spec l (DfracOwn 1))
      (λ w, heap_add_one_spec l w).

  Lemma has_spec_heap_increment_rhs
      (s : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec s E
         (heap_increment_rhs l)
         (heap_increment_rhs_spec l).
  Proof.
    rewrite /heap_increment_rhs /heap_increment_rhs_spec.

    iSpecBind (fill [BinOpLCtx PlusOp #1]).

    - iApply has_spec_heap_load.

    - iIntros (w).
      iApply has_spec_heap_add_one.
  Qed.

  Definition heap_increment_composed_spec
      (l : loc) : spec heap_lang Σ :=
    spec_bind
      (heap_increment_rhs_spec l)
      (λ w, heap_store_spec l w).

  Lemma has_spec_heap_increment_composed
      (s : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec s E
         (heap_increment l)
         (heap_increment_composed_spec l).
  Proof.
    rewrite /heap_increment /heap_increment_composed_spec.

    iSpecBind (fill [StoreRCtx #l]).

    - iApply has_spec_heap_increment_rhs.

    - iIntros (w).
      iApply has_spec_heap_store.
  Qed.

  Definition heap_increment_spec
      (l : loc) : spec heap_lang Σ :=
    spec_exists
      (λ n : Z,
         spec_require (l ↦ #n)
           (spec_ensure
              (λ r, (⌜r = #()⌝ ∗ l ↦ #(n + 1))%I))).

  Lemma heap_increment_composed_refines
      (l : loc) :
    heap_increment_composed_spec l ⊑ heap_increment_spec l.
  Proof.
    intros Φ.
    rewrite
      /heap_increment_composed_spec
      /heap_increment_rhs_spec
      /heap_increment_spec
      /heap_add_one_spec
      /spec_bind
      /heap_load_spec
      /heap_store_spec
      /spec_exists
      /spec_require
      /spec_ensure
      /spec_frame
      /spec_ret /=.

    iIntros "Hpublic".
    iDestruct "Hpublic" as (n) "[Hl HΦ]".

    iExists (#n).
    iSplitL "Hl"; first done.

    iIntros (w) "[%Hw Hl]".
    subst w.

    iExists n.
    iSplit; first done.

    iSplitL "Hl"; first done.
    iIntros "Hl".

    iExists (#n).
    iSplitL "Hl"; first done.

    iIntros (r) "Hr".
    iApply ("HΦ" $! r).
    iExact "Hr".
  Qed.

  Lemma has_spec_heap_increment
      (s : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec s E
         (heap_increment l)
         (heap_increment_spec l).
  Proof.
    iPoseProof
      (has_spec_heap_increment_composed s E l)
      as "Hcomposed".

    iApply (has_spec_mono with "Hcomposed").
    apply heap_increment_composed_refines.
  Qed.

  Lemma wp_heap_increment
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (n : Z) :
    l ↦ #n
      ⊢
    WP heap_increment l @ s; E
      {{ r,
         ⌜r = #()⌝ ∗
         l ↦ #(n + 1) }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (has_spec_heap_increment s E l)
      as "-#Hinc".

    iSpecialize ("Hinc" $! n).
    iSpecialize ("Hinc" with "Hl").
    iExact "Hinc".
  Qed.



  Definition heap_increment_surface_spec
      (l : loc) : spec heap_lang Σ :=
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
      (s : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ JUDGMENT
         heap_increment l @ s; E satisfies
           use (heap_increment_surface_spec l)
       END.
  Proof.
    rewrite heap_increment_surface_spec_expands.
    exact (has_spec_heap_increment s E l).
  Qed.

  Lemma heap_increment_surface_hoare
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (n : Z) :
    ⊢ JUDGMENT
         { l ↦ #n }
         heap_increment l @ s; E
         { r,
           ⌜r = #()⌝ ∗
           l ↦ #(n + 1) }
       END.
  Proof.
    iApplySpec
      (heap_increment_surface_judgment s E l $! n).
  Qed.

  Lemma wp_heap_increment_surface
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (n : Z) :
    l ↦ #n
      ⊢
    WP heap_increment l @ s; E
      {{ r,
         ⌜r = #()⌝ ∗
         l ↦ #(n + 1) }}.
  Proof.
    iIntros "Hl".
    iApplySpec
      (heap_increment_surface_hoare
         s E l n with "Hl").
  Qed.
End increment.

Print Assumptions heap_increment_surface_spec_expands.
Print Assumptions heap_increment_surface_judgment.
Print Assumptions heap_increment_surface_hoare.
Print Assumptions wp_heap_increment_surface.
