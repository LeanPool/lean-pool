/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.List.Infix
public import Lean.Elab.Tactic.Omega

/-! # Uniqueness of the full cancellation between reduced group words -/

@[expose] public section

namespace ART

/-- An explicit cancelling suffix gives the product word when the remaining
two pieces meet without further cancellation. -/
theorem word_mul_of_cancelled {α : Type*} [DecidableEq α]
    (A B : FreeGroup α) (P Q X : List (α × Bool))
    (hA : A.toWord = P ++ X) (hB : B.toWord = FreeGroup.invRev X ++ Q)
    (hred : FreeGroup.IsReduced (P ++ Q)) : (A * B).toWord = P ++ Q := by
  have hAg : A = FreeGroup.mk P * FreeGroup.mk X := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hA
  have hBg : B = (FreeGroup.mk X)⁻¹ * FreeGroup.mk Q := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
      using congrArg FreeGroup.mk hB
  have hprod : A * B = FreeGroup.mk (P ++ Q) := by
    rw [hAg, hBg, mul_assoc, mul_inv_cancel_left, FreeGroup.mul_mk]
  rw [hprod, FreeGroup.toWord_mk, hred.reduce_eq]

/-- Full cancellation is independent of how it is presented. The two reduced
residual decompositions force equal cancelled lengths; equal suffixes of the
first input are then literally equal. -/
theorem maximal_cancellation_unique {α : Type*} [DecidableEq α]
    (A B : FreeGroup α) (P Q X P' Q' X' : List (α × Bool))
    (hA : A.toWord = P ++ X) (hB : B.toWord = FreeGroup.invRev X ++ Q)
    (hred : FreeGroup.IsReduced (P ++ Q))
    (hA' : A.toWord = P' ++ X') (hB' : B.toWord = FreeGroup.invRev X' ++ Q')
    (hred' : FreeGroup.IsReduced (P' ++ Q')) : X = X' := by
  have hprod := word_mul_of_cancelled A B P Q X hA hB hred
  have hprod' := word_mul_of_cancelled A B P' Q' X' hA' hB' hred'
  have hAlen := congrArg List.length (hA.symm.trans hA')
  have hBlen := congrArg List.length (hB.symm.trans hB')
  have hprodlen := congrArg List.length (hprod.symm.trans hprod')
  simp only [List.length_append, FreeGroup.invRev_length] at hAlen hBlen hprodlen
  have hlen : X.length = X'.length := by omega
  have hX : X <:+ A.toWord := ⟨P, hA.symm⟩
  have hX' : X' <:+ A.toWord := ⟨P', hA'.symm⟩
  exact (List.suffix_of_suffix_length_le hX hX' hlen.le).eq_of_length hlen

end ART
