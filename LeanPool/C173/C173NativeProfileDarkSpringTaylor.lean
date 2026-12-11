/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1MomentAlgebra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact dark-variance spring linearization in the frozen graded chart -/
@[expose] public section
noncomputable section
open scoped Topology ContDiff
namespace C173.Call47

/-- Literal (v_k(alpha,kappa)), holding α and temperature fixed. -/
def nativeProfileDarkSpringSlope (α κ T : ℝ) : ℝ :=
  -(T/16) * (24/(α + 4 * κ) ^ 2 + 72/(α + 8 * κ) ^ 2)

/-- The dark variance entering the physical E1 shear is smooth at every
nonnegative spring and positive trap, and this analyticity of the
coefficient is not an extension of the path law. -/
theorem nativeProfile_darkVariance_contDiffAt {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    ContDiffAt ℝ 3 (fun k ↦ nativeProfileDarkVariance α k T) κ := by
  have hL (m : ℝ) : ContDiffAt ℝ 3 (fun k : ℝ ↦ α + m * k) κ :=
    contDiff_const.contDiffAt.add (contDiff_const.contDiffAt.mul contDiff_id.contDiffAt)
  have h₄ : α + 4 * κ ≠ 0 := ne_of_gt (by positivity)
  have h₈ : α + 8 * κ ≠ 0 := ne_of_gt (by positivity)
  unfold nativeProfileDarkVariance
  exact contDiff_const.contDiffAt.mul
    ((contDiff_const.contDiffAt.div (hL 4) h₄).add (contDiff_const.contDiffAt.div (hL 8) h₈))

/-- Verification of the exact physical spring derivative claimed in Eq. (36). -/
theorem nativeProfile_darkVariance_spring_deriv {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    HasDerivAt (fun k ↦ nativeProfileDarkVariance α k T) (nativeProfileDarkSpringSlope α κ
      T) κ := by
  have hL (m : ℝ) : HasDerivAt (fun k : ℝ ↦ α + m * k) m κ := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id κ).const_mul m).const_add α
  have h₄ : α + 4 * κ ≠ 0 := ne_of_gt (by positivity)
  have h₈ : α + 8 * κ ≠ 0 := ne_of_gt (by positivity)
  have hd₄ := (hasDerivAt_const κ (6 : ℝ)).div (hL 4) h₄
  have hd₈ := (hasDerivAt_const κ (9 : ℝ)).div (hL 8) h₈
  apply ((hd₄.fun_add hd₈).const_mul (T/16)).congr_deriv
  unfold nativeProfileDarkSpringSlope
  ring

private theorem inv_affine_error {α κ k m : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    (hm : 0 ≤ m) :
    1/(α + m * k)-1/(α + m * κ) + m * (k-κ)/(α + m * κ) ^ 2 =
      m ^ 2 * (k-κ) ^ 2/((α + m * κ) ^ 2 * (α + m * k)) := by
  have h₁ : α + m * k ≠ 0 := ne_of_gt (by positivity)
  have h₂ : α + m * κ ≠ 0 := ne_of_gt (by positivity)
  field_simp [h₁, h₂]
  ring

/-- A uniform second-order variance error on the whole positive physical
spring half-axis. This justifies replacing the nonlinear first shear by
the exact printed linear coefficient (v_k(k-κ)) in graded localization. -/
theorem nativeProfile_darkVariance_quadratic_error {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) :
    |nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T-
      nativeProfileDarkSpringSlope α κ T * (k-κ)| ≤ (42 * T/α ^ 3)*|k-κ|^2 := by
  have hf (m : ℝ) (hm : 0 ≤ m) :
      m ^ 2 * (k-κ) ^ 2/((α + m * κ) ^ 2 * (α + m * k)) ≤ m ^ 2 * (k-κ) ^ 2/α ^ 3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hκ' : α ≤ α + m * κ := le_add_of_nonneg_right (mul_nonneg hm hκ)
    have hk' : α ≤ α + m * k := le_add_of_nonneg_right (mul_nonneg hm hk)
    calc
      α ^ 3 = α ^ 2 * α := by ring
      _ ≤ (α + m * κ) ^ 2 * (α + m * k) :=
        mul_le_mul (pow_le_pow_left₀ hα.le hκ' 2) hk' hα.le (by positivity)
  let e (m : ℝ) := m ^ 2 * (k-κ) ^ 2/((α + m * κ) ^ 2 * (α + m * k))
  have hErr : nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T-
      nativeProfileDarkSpringSlope α κ T * (k-κ) = (T/16) * (6 * e 4 + 9 * e 8) := by
    have h₄ := inv_affine_error hα hκ hk (m := 4) (by norm_num)
    have h₈ := inv_affine_error hα hκ hk (m := 8) (by norm_num)
    unfold e nativeProfileDarkVariance nativeProfileDarkSpringSlope
    rw [← h₄, ← h₈]
    ring
  rw [hErr, abs_of_nonneg (by unfold e; positivity), sq_abs]
  have hp := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hf 4 (by norm_num)) (by norm_num : (0 : ℝ) ≤ 6))
      (mul_le_mul_of_nonneg_left (hf 8 (by norm_num)) (by norm_num : (0 : ℝ) ≤ 9)))
    (by positivity : 0 ≤ T/16)
  convert hp using 1; ring

end C173.Call47
