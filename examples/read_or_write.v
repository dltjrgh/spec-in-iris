(** A dependent branching specification for a conditional HeapLang program. *)
From iris.heap_lang Require Import lang notation proofmode.
From spec_in_iris Require Import has_spec notation spec.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.notation.

Section read_or_write.
  Context `{!heapGS Σ}.

  Definition read_or_write
      (c : val)
      (l : loc)
      (new : val) : expr :=
    if: c then
      #l <- new
    else
      ! #l.

  Definition read_or_write_spec
      (c : val)
      (l : loc)
      (new : val) : spec heap_lang Σ :=
    SPEC
      require b : bool, ⌜c = #b⌝;
      require old : val, l ↦ old;
      if b then
        ensure r,
          ⌜r = #()⌝ ∗
          l ↦ new
      else
        ensure r,
          ⌜r = old⌝ ∗
          l ↦ old
    END.

  Lemma read_or_write_correct
      (s : stuckness)
      (E : coPset)
      (c : val)
      (l : loc)
      (new : val) :
    ⊢ JUDGMENT
         read_or_write c l new @ s; E satisfies
           use (read_or_write_spec c l new)
       END.
  Proof.
    rewrite /read_or_write_spec has_spec_exists_require.
    iIntros (b) "%Hc".
    subst c.

    rewrite has_spec_exists_require.
    iIntros (old) "Hl".
    destruct b.
    - rewrite /spec_if /= has_spec_ensure /read_or_write.
      wp_if_true.
      wp_store.
      iFrame.
      done.
    - rewrite /spec_if /= has_spec_ensure /read_or_write.
      wp_if_false.
      wp_load.
      iFrame.
      done.
  Qed.
End read_or_write.
