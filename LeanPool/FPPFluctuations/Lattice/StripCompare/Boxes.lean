/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.L1Norm
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationScale
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Order.Interval.Finset.Basic

/-! Finite planar vertex boxes and bounds for longitudinal displacements. -/

@[expose] public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- The box of integer radius `r` around `x` in the maximum norm. -/
def stripCompareBox (x : Vertex 1) (r : ℕ) : Finset (Vertex 1) :=
  ((Finset.Icc (x.1 - r) (x.1 + r)) ×ˢ
    (Finset.Icc (x.2 0 - r) (x.2 0 + r))).image fun z => vtx z.1 z.2

theorem stripCompare_mem_box {x y : Vertex 1} {r : ℕ}
    (hy : ‖point y - point x‖ ≤ (r : ℝ)) : y ∈ stripCompareBox x r := by
  have hfst := (stripCompare_abs_fst_le_norm (point y - point x)).trans hy
  have hsnd := (stripCompare_abs_snd_le_norm (point y - point x)).trans hy
  change |(y.1 : ℝ) - (x.1 : ℝ)| ≤ (r : ℝ) at hfst
  change |(y.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ (r : ℝ) at hsnd
  have hfst' : |y.1 - x.1| ≤ (r : ℤ) := by exact_mod_cast hfst
  have hsnd' : |y.2 0 - x.2 0| ≤ (r : ℤ) := by exact_mod_cast hsnd
  obtain ⟨hl, hu⟩ := abs_le.mp hfst'
  obtain ⟨hl', hu'⟩ := abs_le.mp hsnd'
  apply Finset.mem_image.mpr
  refine ⟨(y.1, y.2 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
  exact Prod.ext rfl (funext fun j => congrArg y.2 (Subsingleton.elim 0 j))

theorem stripCompare_card_box_le (x : Vertex 1) (r : ℕ) :
    (stripCompareBox x r).card ≤ (2 * r + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, pow_two]
  have h (z : ℤ) : (z + (r : ℤ) + 1 - (z - (r : ℤ))).toNat = 2 * r + 1 := by omega
  rw [h, h]

theorem stripCompare_l1Norm_le (x y : Vertex 1) :
    (l1Norm (y - x) : ℝ) ≤ 2 * ‖point y - point x‖ := by
  have hd : l1Dist 0 (y - x) = l1Norm (y - x) := by
    rw [l1Dist_comm]
    simp [l1Dist, l1Norm]
  simpa [hd, point_sub, one_add_one_eq_two] using l1Dist_zero_le_norm_point (y - x)

theorem stripCompare_l1Dist_faces {L : ℝ} {n : ℕ} {a i z : ℤ}
    (hs : |(z : ℝ) - i| ≤ L * n) :
    (l1Dist (vtx a i) (vtx (a + n) z) : ℝ) ≤ (1 + L) * n := by
  have hl : (l1Dist (vtx a i) (vtx (a + n) z) : ℝ) = n + |(z : ℝ) - i| := by
    simp [l1Dist, vtx, Nat.cast_add, Nat.cast_natAbs, abs_sub_comm (i : ℝ) z]
  rw [hl, add_mul, one_mul]
  exact add_le_add_right hs _

theorem stripCompare_norm_chord_le {L : ℝ} {n : ℕ} {a i z : ℤ}
    (hs : |(z : ℝ) - i| ≤ L * n) :
    ‖point (vtx (a + n) z) - point (vtx a i)‖ ≤ (1 + L) * n := by
  obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist (vtx a i) (vtx (a + n) z)
  have he := norm_point_sub_le_length p
  rw [norm_sub_rev, hp] at he
  exact he.trans (stripCompare_l1Dist_faces hs)

/-- If two displacements are close in direction and the reference direction has longitudinal
component of absolute value greater than `ε`, the first displacement has nonzero first coordinate.
-/
theorem stripCompare_fst_ne_zero_of_direction {v w : Pt 1} {ε : ℝ}
    (hw : ε < |w.fst| / ‖w‖)
    (hdir : ‖(‖v‖ : ℝ)⁻¹ • v - (‖w‖ : ℝ)⁻¹ • w‖ ≤ ε) : v.fst ≠ 0 := by
  intro hv
  have hn := (stripCompare_abs_fst_le_norm _).trans hdir
  change |‖v‖⁻¹ * v.fst - ‖w‖⁻¹ * w.fst| ≤ ε at hn
  rw [hv, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    ← div_eq_inv_mul] at hn
  exact hw.not_ge hn

end FPPLattice

end
