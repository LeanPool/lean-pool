/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173CollectiveCommutator
import Mathlib.Tactic.Ring

/-! Carré du champ and strength-power words for the original C173 generator. -/

@[expose] public section

open MvPolynomial C173CollectiveCommutator

namespace C173.PhysicalWords

variable {ι : Type*} [Fintype ι]

private theorem firstOrder_eq_sum (w : ι → Poly ι) (p : Poly ι) :
    firstOrder w p = ∑ i, w i * pderiv i p := by
  simp only [firstOrder, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  rfl

/-- Eq. (13) for the original polynomial generator, with any drift. -/
theorem physical_double_mul (T : ℝ) (F : ι → Poly ι) (f g : Poly ι) :
    comm (comm (physicalOp T F) (mulOp f)) (mulOp g) =
      mulOp ((-2 * T) • ∑ i, pderiv i f * pderiv i g) := by
  rw [physical_comm_mul]
  apply LinearMap.ext
  intro p
  let w (i : ι) := pderiv i f
  change (physicalOp T F f * (g * p) + (-2 * T) • firstOrder w (g * p)) -
    g * (physicalOp T F f * p + (-2 * T) • firstOrder w p) =
    ((-2 * T) • ∑ i, w i * pderiv i g) * p
  have hw : firstOrder w (g * p) = (∑ i, w i * pderiv i g) * p +
      g * firstOrder w p := by
    simp only [firstOrder_eq_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_mul]
    ring
  rw [hw]
  simp only [Algebra.smul_def]
  ring

/-- One step of the original-generator recursion producing the linear strength powers. -/
theorem physical_quadratic_linear (T : ℝ) (hT : T ≠ 0) (F : ι → Poly ι)
    (c : ℝ) (a w : ι → ℝ) :
    (-4 * T)⁻¹ • (comm (comm (physicalOp T F) (mulOp (weightedQuadratic a + C c)))
        (mulOp (weightedReadout w))) =
      mulOp (weightedReadout fun i ↦ a i * w i) := by
  rw [physical_double_mul, ← ground_double_mul T 0, ground_quadratic_linear,
    smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hT), one_smul]

/-- Eq. (14) evaluated in the original polynomial generator. -/
theorem physical_strength_sum (T : ℝ) (hT : T ≠ 0) (F : ι → Poly ι) (w : ι → ℝ) :
    (-2 * T)⁻¹ • (comm (comm (physicalOp T F) (mulOp readout))
        (mulOp (weightedReadout w))) =
      (∑ i, w i) • (LinearMap.id : Op ι) := by
  rw [physical_double_mul, ← ground_double_mul T 0, ground_linear_linear,
    smul_smul, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hT), one_mul]

/-- The unweighted double commutator reads the calibrated noise scale `2TN`. -/
theorem physical_unweighted_scale (T : ℝ) (F : ι → Poly ι) :
    comm (comm (physicalOp T F) (mulOp readout)) (mulOp readout) =
      (-2 * T * (Fintype.card ι : ℝ)) • (LinearMap.id : Op ι) := by
  rw [physical_double_mul, ← ground_double_mul T 0, double_comm_readout]

end C173.PhysicalWords
