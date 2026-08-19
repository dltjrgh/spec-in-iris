(** Generic proof-mode and [SpecMono] regression tests. *)
From iris.bi Require Import telescopes.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris.spec Require Import atomic proofmode.
From spec_in_iris.prelude Require Import options.

Section proofmode.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma proofmode_apply_dependent_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
      ⊢
    (∀ x,
       A x -∗
       WP e @ s; E {{ Q x }}).
  Proof.
    iIntros "Hspec" (x) "HA".
    iSpecialize ("Hspec" $! x).
    iSpecialize ("Hspec" with "HA").
    iExact "Hspec".
  Qed.

  Lemma proofmode_apply_if_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    has_spec s E e
      (spec_exists
         (λ x,
            spec_require (A x)
              (spec_if (cond x)
                (spec_require (P_then x)
                  (spec_ensure (Q_then x)))
                (spec_require (P_else x)
                  (spec_ensure (Q_else x))))))
      ⊢
    (∀ x,
       A x -∗
       (if cond x
        then P_then x -∗
             WP e @ s; E {{ Q_then x }}
        else P_else x -∗
             WP e @ s; E {{ Q_else x }}))%I.
  Proof.
    iIntros "Hspec" (x) "HA".
    iSpecialize ("Hspec" $! x).
    iSpecialize ("Hspec" with "HA").

    iDestruct (has_spec_if with "Hspec") as "Hspec".
    destruct (cond x); iIntros "HP";
      iSpecialize ("Hspec" with "HP"); iExact "Hspec".
  Qed.

  Lemma programmed_spec_mono_smoke
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    SpecMono
      (spec_exists
         (λ x,
            spec_require (A x)
              (spec_require (R x)
                (spec_if (cond x)
                  (spec_require (P_then x)
                    (spec_ensure (Q_then x)))
                  (spec_require (P_else x)
                    (spec_ensure (Q_else x))))))).
  Proof.
    apply spec_exists_spec_mono.
    intros x.
    typeclasses eauto.
  Qed.

  Lemma programmed_spec_post_weaken
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ)
      (Φ Ψ : val Λ → iProp Σ)
      (HΦΨ : ∀ v, Φ v ⊢ Ψ v) :
    spec_exists
      (λ x,
         spec_require (A x)
           (spec_require (R x)
             (spec_if (cond x)
               (spec_require (P_then x)
                 (spec_ensure (Q_then x)))
               (spec_require (P_else x)
                 (spec_ensure (Q_else x)))))) Φ
      ⊢
    spec_exists
      (λ x,
         spec_require (A x)
           (spec_require (R x)
             (spec_if (cond x)
               (spec_require (P_then x)
                 (spec_ensure (Q_then x)))
               (spec_require (P_else x)
                 (spec_ensure (Q_else x)))))) Ψ.
  Proof.
    apply spec_mono.
    exact HΦΨ.
  Qed.
  Lemma programmed_spec_right_unit_smoke
      {X : Type}
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    spec_bind
      (spec_exists
        (λ x, spec_require (A x) (spec_ensure (Q x))))
      (λ v, spec_ret v)
    ≡ spec_exists
        (λ x, spec_require (A x) (spec_ensure (Q x))).
  Proof.
    apply spec_bind_ret_r.
    typeclasses eauto.
  Qed.
  Lemma spec_frame_mono_smoke
      (R P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    SpecMono
      (spec_frame R
        (spec_require P (spec_ensure Q))).
  Proof.
    typeclasses eauto.
  Qed.
  Lemma spec_bind_mono_smoke
      (P : iProp Σ)
      (Q : val Λ → iProp Σ)
      (R : val Λ → val Λ → iProp Σ) :
    SpecMono
      (spec_bind
         (spec_require P (spec_ensure Q))
         (λ v,
            spec_require (Q v)
              (spec_ensure (R v)))).
  Proof.
    typeclasses eauto.
  Qed.

  Lemma spec_atomic_mono_smoke
      {TA TB TP : tele}
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      (P : iProp Σ) :
    SpecMono (spec_require P (spec_atomic E α β POST f)).
  Proof.
    typeclasses eauto.
  Qed.
End proofmode.
