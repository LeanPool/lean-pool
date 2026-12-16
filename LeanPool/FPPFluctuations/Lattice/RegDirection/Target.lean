/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Analysis.Normed.Module.Normalize

/-! Rounding the terminal height changes the unit direction by at most the inverse length. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance.Infra.FPP NormedSpace

theorem reg_direction_target_norm_ge (n : ℕ) (t : ℝ) :
    (n : ℝ) ≤ ‖point (regTarget n t) - point (0 : Vertex 1)‖ := by
  have h := stripCompare_abs_fst_le_norm (point (regTarget n t) - point (0 : Vertex 1))
  change |((n : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ _ at h
  simpa only [Int.cast_natCast, Int.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ)
    ≤ n)] using h

private theorem reg_direction_norm_normalize_sub_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {v u : V} (hv : v ≠ 0) (hu : u ≠ 0) :
    ‖NormedSpace.normalize v - NormedSpace.normalize u‖ ≤ 2 * ‖v - u‖ / ‖v‖ := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hfirst : ‖NormedSpace.normalize v - ‖v‖⁻¹ • u‖ = ‖v - u‖ / ‖v‖ := by
    rw [NormedSpace.normalize, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
      div_eq_inv_mul]
  have hsecond : ‖‖v‖⁻¹ • u - NormedSpace.normalize u‖ = |‖u‖ - ‖v‖| / ‖v‖ := by
    have heq : ‖v‖⁻¹ • u - NormedSpace.normalize u =
        ((‖u‖ - ‖v‖) / ‖v‖) • NormedSpace.normalize u := by
      calc
        _ = ‖v‖⁻¹ • (‖u‖ • NormedSpace.normalize u) - NormedSpace.normalize u :=
          congrArg (fun z : V => ‖v‖⁻¹ • z - NormedSpace.normalize u) (norm_smul_normalize u).symm
        _ = ((‖v‖⁻¹ * ‖u‖) - 1) • NormedSpace.normalize u := by
          rw [sub_smul, one_smul, smul_smul]
        _ = _ := by
          congr 1
          field_simp [hvp.ne']
    rw [heq, norm_smul, norm_normalize hu, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hvp]
  calc
    _ ≤ ‖NormedSpace.normalize v - ‖v‖⁻¹ • u‖ + ‖‖v‖⁻¹ • u - NormedSpace.normalize u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [hfirst, hsecond, ← add_div, two_mul]
      exact div_le_div_of_nonneg_right
        (add_le_add_right (abs_norm_sub_norm_le u v |>.trans_eq (norm_sub_rev u v)) _) hvp.le

private theorem reg_direction_round_norm_le (s : ℝ) :
    ‖pt2 0 ((round s : ℝ) - s)‖ ≤ 1 / 2 := by
  have hsq : ‖pt2 0 ((round s : ℝ) - s)‖ ^ 2 = ((round s : ℝ) - s) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [pt2, Real.norm_eq_abs, sq_abs]
  have he : |(round s : ℝ) - s| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round s
  rw [← sq_abs ((round s : ℝ) - s)] at hsq
  apply le_of_sq_le_sq _ (by norm_num)
  rw [hsq]
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

/-- The normalized rounded endpoint displacement differs from the slope direction
by at most `1 / n`, uniformly in the slope. -/
theorem reg_direction_target_rounding (n : ℕ) (hn : 0 < n) (t : ℝ) :
    let v := point (regTarget n t) - point (0 : Vertex 1)
    ‖‖v‖⁻¹ • v - ‖pt2 1 t‖⁻¹ • pt2 1 t‖ ≤ 1 / (n : ℝ) := by
  let v := point (regTarget n t) - point (0 : Vertex 1)
  let u := (n : ℝ) • pt2 1 t
  have hv := reg_direction_target_norm_ge n t
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hvp : 0 < ‖v‖ := hn'.trans_le hv
  have ht : pt2 1 t ≠ 0 := by
    intro he
    have h := congrArg (fun z : Pt 1 => z.fst) he
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  have hu : u ≠ 0 := smul_ne_zero hn'.ne' ht
  have hdiff : v - u = pt2 0 ((round ((n : ℝ) * t) : ℝ) - (n : ℝ) * t) := by
    apply pt_ext
    · change (((n : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) - (n : ℝ) * 1 = 0
      simp only [Int.cast_natCast, Int.cast_zero, sub_zero, mul_one, sub_self]
    · ext i
      change ((round ((n : ℝ) * t) : ℝ) - ((0 : ℤ) : ℝ)) - (n : ℝ) * t = _
      rw [Int.cast_zero, sub_zero]
      rfl
  change ‖NormedSpace.normalize v - NormedSpace.normalize (pt2 1 t)‖ ≤ _
  rw [← normalize_smul_of_pos hn' (pt2 1 t)]
  calc
    _ ≤ 2 * ‖v - u‖ / ‖v‖ := reg_direction_norm_normalize_sub_le (norm_pos_iff.mp hvp) hu
    _ ≤ 1 / ‖v‖ := by
      apply div_le_div_of_nonneg_right _ hvp.le
      rw [hdiff]
      linarith only [reg_direction_round_norm_le ((n : ℝ) * t)]
    _ ≤ _ := one_div_le_one_div_of_le hn' hv

end FPPLattice
