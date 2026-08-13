From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From spec_in_iris Require Import spec_core.

Local Open Scope bi_scope.

Section spec_atomic.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.

  Definition spec_atomic
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      : @spec Λ Σ :=
    Spec (λ Φ,
      atomic_update
        (⊤ ∖ E) ∅
        α β
        (λ.. x y,
          ∀.. z,
            POST x y z -∗? Φ (f x y z))).

  Lemma has_spec_atomic_iff
      (e : expr Λ)
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ) :
    has_spec NotStuck ⊤ e (spec_atomic E α β POST f)
      ⊣⊢
    atomic_wp e E α β POST f.
  Proof.
    rewrite /has_spec /spec_atomic /atomic_wp /=.
    done.
  Qed.

  Print Assumptions has_spec_atomic_iff.
End spec_atomic.
