From iris.heap_lang Require Import
  lang proofmode notation.
From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From spec_in_iris Require Import
  spec_core
  spec_atomic
  spec_refinement
  spec_bind
  spec_atomic_bind
  spec_pure
  spec_monotone
  spec_judgment
  spec_structural
  spec_tactics
  heap_faa_atomic_example
  heap_cas_faa_atomic_example.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec_dsl.
Local Open Scope bi_scope.

Section heap_cas_faa_private_post_example.
  Context `{!heapGS Σ}.

  Definition heap_cas_faa_receipt : heap_lang.val :=
    λ: "l" "p" "k",
      let: "old" := heap_cas_faa "l" "k" in
      "p" <- "old";;
      "old".

  Definition heap_cas_faa_receipt_ctx
      (p : loc) : heap_lang.expr → heap_lang.expr :=
    fill
      [AppRCtx
         (λ: "old",
            #p <- "old";;
            "old")%E].

  Definition heap_cas_faa_receipt_atomic_spec
      (E : coPset)
      (l p : loc)
      (k : Z) : @spec heap_lang Σ :=
    spec_atomic
      (TA := [tele n : Z])
      (TB := [tele])
      (TP := [tele])
      E
      (tele_app
         (λ n : Z,
            l ↦ #n))
      (tele_app
         (λ n : Z,
            tele_app
              (l ↦ #(n + k))))
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app
                (Some (p ↦ #n)))))
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app #n))).

  Definition heap_cas_faa_receipt_spec
      (E : coPset)
      (l p : loc)
      (k : Z) : @spec heap_lang Σ :=
    spec_core.require
      (p ↦ #())
      (heap_cas_faa_receipt_atomic_spec E l p k).

  Lemma heap_cas_faa_receipt_spec_via_bind_refines
      (E : coPset)
      (l p : loc)
      (k : Z) :
    spec_refines
      (spec_bind
         (heap_faa_atomic_spec E l k)
         (λ v,
            spec_core.require
              (p ↦ #())
              (spec_core.ensure
                (λ r,
                   ⌜r = v⌝ ∗
                   p ↦ v))))
      (heap_cas_faa_receipt_spec E l p k).
  Proof.
    unfold
      heap_faa_atomic_spec,
      heap_cas_faa_receipt_spec,
      heap_cas_faa_receipt_atomic_spec.

    eapply
      (spec_bind_atomic_suffix_refines
         (TA := [tele n : Z])
         (TB := [tele])
         (TP := [tele])
         E
         (tele_app
            (λ n : Z,
               l ↦ #n))
         (tele_app
            (λ n : Z,
               tele_app
                 (l ↦ #(n + k))))
         (tele_app
            (λ n : Z,
               tele_app
                 (tele_app #n)))
         (p ↦ #())
         (λ v,
            p ↦ v)
         (λ v,
            v)).
  Qed.

  Lemma heap_cas_faa_receipt_suffix
      (p : loc)
      (v : heap_lang.val) :
    ⊢ has_spec NotStuck ⊤
        (heap_cas_faa_receipt_ctx p (of_val v))
        (spec_core.require
           (p ↦ #())
           (spec_core.ensure
              (λ r,
                 ⌜r = v⌝ ∗
                 p ↦ v))).
  Proof.
    rewrite has_spec_require_ensure_iff.
    iIntros "Hp".

    rewrite /heap_cas_faa_receipt_ctx /=.
    wp_pures.
    wp_store.

    iFrame.
    done.
  Qed.

  Lemma heap_cas_faa_receipt_body_judgment
      (E : coPset)
      (l p : loc)
      (k : Z) :
    ⊢ has_spec NotStuck ⊤
        (heap_cas_faa_receipt_ctx
           p
           (heap_cas_faa #l #k))
        (heap_cas_faa_receipt_spec E l p k).
  Proof.
    unfold
      heap_cas_faa_receipt_spec,
      heap_cas_faa_receipt_atomic_spec.

    iApply
      (has_spec_atomic_suffix_ctx
         (TA := [tele n : Z])
         (TB := [tele])
         (TP := [tele])
         (heap_cas_faa_receipt_ctx p)
         (heap_cas_faa #l #k)
         E
         (tele_app
            (λ n : Z,
               l ↦ #n))
         (tele_app
            (λ n : Z,
               tele_app
                 (l ↦ #(n + k))))
         (tele_app
            (λ n : Z,
               tele_app
                 (tele_app #n)))
         (p ↦ #())
         (λ v,
            p ↦ v)
         (λ v,
            v)).

    - iApply heap_cas_faa_atomic_judgment.
    - iIntros (v).
      iApply heap_cas_faa_receipt_suffix.
  Qed.

  Lemma heap_cas_faa_receipt_spec_iff
      (E : coPset)
      (l p : loc)
      (k : Z) :
    has_spec NotStuck ⊤
      (heap_cas_faa_receipt #l #p #k)
      (heap_cas_faa_receipt_spec E l p k)
    ⊣⊢
    (p ↦ #() -∗
     <<{ ∀∀ n : Z, l ↦ #n }>>
       heap_cas_faa_receipt #l #p #k @ E
     <<{
       l ↦ #(n + k) |
       RET #n;
       p ↦ #n
     }>>).
  Proof.
    rewrite
      /heap_cas_faa_receipt_spec
      spec_structural.has_spec_require_iff.
    rewrite
      /heap_cas_faa_receipt_atomic_spec
      has_spec_atomic_iff.
    done.
  Qed.

  Lemma heap_cas_faa_receipt_pure_exec
      (l p : loc)
      (k : Z) :
    ∃ n,
      PureExec True n
        (heap_cas_faa_receipt #l #p #k)
        (heap_cas_faa_receipt_ctx
           p
           (heap_cas_faa #l #k)).
  Proof.
    eexists.
    unfold heap_cas_faa_receipt, heap_cas_faa_receipt_ctx.
    intros _.
    let rec solve_pure_steps _ :=
      first
        [ constructor
        | lazymatch goal with
          | |- @relations.nsteps _ ?R ?n ?current ?target =>
              eapply relations.nsteps_l;
              [ lazymatch goal with
                | |- pure_step ?current ?next =>
                    let current := eval simpl in current in
                    reshape_expr current ltac:(fun K e' =>
                      let e2 := open_constr:(_) in
                      let Hexec := fresh "Hexec" in
                      assert (PureExec True 1 e' e2) as Hexec
                        by tc_solve;
                      exact
                        (relations.nsteps_once_inv _ _
                           (pure_exec_fill
                              K True 1 e' e2 Hexec I)))
                end
              | solve_pure_steps () ]
          end ] in
    solve_pure_steps ().
  Qed.

  Lemma heap_cas_faa_receipt_judgment
      (E : coPset)
      (l p : loc)
      (k : Z) :
    ⊢ JUDGMENT
         heap_cas_faa_receipt #l #p #k
           @ NotStuck; ⊤ satisfies
         use (heap_cas_faa_receipt_spec E l p k)
       END.
  Proof.
    destruct
      (heap_cas_faa_receipt_pure_exec l p k)
      as (n & Hexec).
    iApply
      (has_spec_pure_exec
         NotStuck ⊤
         True n
         (heap_cas_faa_receipt #l #p #k)
         (heap_cas_faa_receipt_ctx
            p
            (heap_cas_faa #l #k))
         (heap_cas_faa_receipt_spec E l p k)
         Hexec I).
    iApply heap_cas_faa_receipt_body_judgment.
  Qed.

  Lemma wp_heap_cas_faa_receipt_client
      (E : coPset)
      (l p : loc)
      (n k : Z) :
    l ↦ #n ∗ p ↦ #()
    ⊢
    WP heap_cas_faa_receipt #l #p #k
      {{ r,
         ⌜r = #n⌝ ∗
         l ↦ #(n + k) ∗
         p ↦ #n }}.
  Proof.
    iIntros "[Hl Hp]".

    iApplySpec
      (heap_cas_faa_receipt_judgment
         E l p k with "Hp").

    simpl.
    iAuIntro.
    iAaccIntro with "Hl".
    - iIntros "Hl".
      iModIntro.
      iExact "Hl".
    - iIntros "Hl !>".
      iIntros "Hp".
      iSplit; first done.
      iFrame.
  Qed.

  Lemma heap_cas_faa_receipt_spec_mono
      (E : coPset)
      (l p : loc)
      (k : Z) :
    SpecMono
      (heap_cas_faa_receipt_spec E l p k).
  Proof.
    unfold heap_cas_faa_receipt_spec.
    typeclasses eauto.
  Qed.

  Print Assumptions heap_cas_faa_receipt_spec_iff.
  Print Assumptions heap_cas_faa_receipt_spec_via_bind_refines.
  Print Assumptions heap_cas_faa_receipt_suffix.
  Print Assumptions heap_cas_faa_receipt_body_judgment.
  Print Assumptions heap_cas_faa_receipt_judgment.
  Print Assumptions wp_heap_cas_faa_receipt_client.
  Print Assumptions heap_cas_faa_receipt_spec_mono.
End heap_cas_faa_private_post_example.
