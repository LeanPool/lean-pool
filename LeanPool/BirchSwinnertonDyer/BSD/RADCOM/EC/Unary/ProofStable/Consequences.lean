/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofStable
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofStable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover.Consequences

/-! # Consequences of `UnaryStableInput` -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Function

public instance unaryStable : UnaryStable where
  stable {E F} _ _ _ {L d a} h hd K ι hι := by
    have : Finite K := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
    have : Finite ι := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
    have := UnaryCover.infinite E F
    let := Fintype.ofFinite K
    let := Fintype.ofFinite ι
    have hc : (Fintype.card (ι × K) : ℤ) = d := by
      simpa [Nat.card_eq_fintype_card] using hι
    obtain ⟨x,hi⟩ := exists_reps (ι := ι) K
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨t,ht⟩ := UnaryCover.surjective E F hd.ne'
      (b - ∑ i : ι × K, (x i.1 + i.2.val))
    have hi' : Injective (fun i : ι × K => t + x i.1 + i.2.val) := by
      simp_rw [add_assoc]
      exact fun _ _ e => hi (add_left_cancel e)
    refine ⟨fun i => t + x i, hi', UnaryStableInput.eval h hd hc _ hi' ?_⟩
    simp_rw [add_assoc]
    beta_reduce at ht
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul, hc,
      ht, sub_add_cancel]

end OAI.NumberTheory.BSD.RADCOM
