/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic

/-! # Coefficient readback for the fourth-order profile

The cancellation in (F6), the reflection weights in (B6), and the conversion
from a checked fourth-order root-density limit to the squared norm in (31).
-/

@[expose] public section

namespace C173.SpringProfile

open Filter Set
open scoped Topology BigOperators

/-- Equation (37) cancels the score-product terms of (F6) pointwise. -/
theorem spring_product_cancellation
    (score₁ trapScore vₖ spring₁ spring₂ trap₁ : ℝ)
    (h37 : spring₁ = 3 * vₖ * trapScore) :
    spring₂ / 2 + score₁ * spring₁ / 4 -
        3 * vₖ * (trap₁ / 2 + trapScore * score₁ / 4) =
      (spring₂ - 3 * vₖ * trap₁) / 2 := by
  rw [h37]
  ring

/-- The six reflected weights of the artificial half-space extension. -/
def reflectionWeight : Fin 6 → ℤ := ![21, -70, 105, -84, 35, -6]

/-- The left extension in (B6) matches each boundary jet through order five. -/
theorem reflection_preserves_jet (r : Fin 6) :
    ∑ j : Fin 6, reflectionWeight j * (-(j.val + 1 : ℤ)) ^ r.val = 1 := by
  fin_cases r <;> norm_num [Fin.sum_univ_succ, reflectionWeight]

/-- Equation (31)'s quarter factor from the actual root-density norm, once the
normalized fourth-order root difference has been identified in `L²`. -/
theorem fourth_order_squared_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {rootDifference : ℝ → H} {q₄ : H}
    (hroot : Tendsto (fun g : ℝ ↦ (g ^ 4)⁻¹ • rootDifference g)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • q₄))) :
    Tendsto (fun g : ℝ ↦ ‖rootDifference g‖ ^ 2 / g ^ 8)
      (𝓝[>] 0) (𝓝 (‖q₄‖ ^ 2 / 4)) := by
  have h := hroot.norm.pow 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    show ((1 / 2 : ℝ) * ‖q₄‖) ^ 2 = ‖q₄‖ ^ 2 / 4 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hgpos : 0 < g := hg
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (g ^ 4 : ℝ)⁻¹)]
  field_simp [hgpos.ne']

end C173.SpringProfile
