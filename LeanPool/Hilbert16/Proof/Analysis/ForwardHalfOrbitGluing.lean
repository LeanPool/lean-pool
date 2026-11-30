/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitGluing
public import Mathlib.Analysis.ODE.Transform

/-! # Appending a forward half-orbit to a finite passage

Source: §2.3, lines 232–250, the stable branch continuation.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- Join a finite solution to a forward solution at their common endpoint.
Source: §2.3, lines 232–250. Reverse time, apply `halfOrbitGluing` to the negated
field, and reverse time again. The two agreement assertions include the seam. -/
theorem forwardHalfOrbitGluing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E → E) (a b : ℝ) (hab : a ≤ b) (α β : ℝ → E)
    (hα : IsIntegralCurveOn α v (Icc a b)) (hβ : IsIntegralCurveOn β v (Ici b))
    (hjoin : α b = β b) :
    ∃ γ : ℝ → E, IsIntegralCurveOn γ v (Ici a) ∧
      EqOn γ α (Icc a b) ∧ EqOn γ β (Ici b) := by
  have hα' : IsIntegralCurveOn (fun t ↦ α (-t)) (fun t z ↦ -v (-t) z)
      (Icc (-b) (-a)) := by
    simpa [IsIntegralCurveOn, Function.comp_def, Set.preimage, Set.Icc, le_neg, neg_le, and_comm]
      using hα.comp_mul (-1)
  have hβ' : IsIntegralCurveOn (fun t ↦ β (-t)) (fun t z ↦ -v (-t) z)
      (Iic (-b)) := by
    simpa [IsIntegralCurveOn, Function.comp_def, Set.preimage, Set.Ici, Set.Iic, le_neg, neg_le]
      using hβ.comp_mul (-1)
  obtain ⟨δ, hδ, hl, hr⟩ := halfOrbitGluing (fun t z ↦ -v (-t) z)
    (-b) (-a) (neg_le_neg hab) _ _ hβ' hα' (by simpa using hjoin.symm)
  refine ⟨fun t ↦ δ (-t), ?_, ?_, ?_⟩
  · simpa [IsIntegralCurveOn, Function.comp_def, Set.preimage, Set.Ici, Set.Iic, le_neg, neg_le]
      using hδ.comp_mul (-1)
  · intro t ht
    simpa using hr (show -t ∈ Icc (-b) (-a) from ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩)
  · intro t ht
    simpa using hl (show -t ∈ Iic (-b) from neg_le_neg (show b ≤ t from ht))

end Hilbert16
