/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Basic

/-! # Finite-time solutions for bounded globally Lipschitz fields

Source: the finite-time continuation argument underlying corrected §2.4 Lemma 2.3.
This is a direct specialization of Mathlib's Picard–Lindelöf theorem.
-/

@[expose] public section

open Set Metric
open scoped NNReal

namespace Hilbert16

/-- A bounded globally Lipschitz autonomous field has a solution on any finite forward interval.

Source: corrected §2.4 Lemma 2.3; DAG G11B_BoundedLipschitzIntegralCurve.
Proof: use Picard–Lindelöf on the ball of radius `L*time` about the initial state,
with initial-state radius zero. The global assumptions imply the ball hypotheses,
and the required displacement estimate is the equality `L*time = L*time`.
The Picard iteration theorem uses an iterate contraction and imposes no smallness
condition on `K*time`. This also works when the bound or the duration is zero.
-/
theorem boundedLipschitzIntegralCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : E → E) (K L : ℝ≥0) (hK : LipschitzWith K X) (hL : ∀ x, ‖X x‖ ≤ L)
    (x₀ : E) (time : ℝ) (htime : 0 ≤ time) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurveOn γ (fun _ z ↦ X z) (Icc 0 time) := by
  have hpl : IsPicardLindelof (fun _ z ↦ X z)
      (⟨0, le_rfl, htime⟩ : Icc (0 : ℝ) time) x₀
      ⟨(L : ℝ) * time, mul_nonneg L.coe_nonneg htime⟩ 0 L K := by
    refine ⟨fun _ _ ↦ hK.lipschitzOnWith, fun _ _ ↦ continuousOn_const,
      fun _ _ x _ ↦ hL x, ?_⟩
    change (L : ℝ) * max (time - 0) (0 - 0) ≤ (L : ℝ) * time - 0
    simp [max_eq_left htime]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

end Hilbert16
