/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRUnique
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Characterization and testing of the amplitude-dependent scale

The positive solution of equation `qA` is obtained by rescaling the unit-amplitude
solution. Convexity at the origin makes the ratio in the testing inequality
monotone in the positive candidate.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem scaleRA_spec (μ : PtNorm 1) {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (t : ℝ) :
    0 < scaleRA μ A s t ∧
      s * secondDiff μ t (scaleRA μ A s t ^ 2 / (A ^ 2 * s)) = scaleRA μ A s t := by
  have ha : 0 < A ^ 2 := pow_pos hA _
  obtain ⟨hpos, heq⟩ := scaleR_spec μ (div_pos hs ha) t
  let R := scaleR μ (s / A ^ 2) t
  change 0 < A ^ 2 * R ∧ s * secondDiff μ t ((A ^ 2 * R) ^ 2 / (A ^ 2 * s)) = A ^ 2 * R
  refine ⟨mul_pos ha hpos, ?_⟩
  rw [show (A ^ 2 * R) ^ 2 / (A ^ 2 * s) = R ^ 2 / (s / A ^ 2) by
    field_simp [ha.ne', hs.ne']]
  have heq' : s * secondDiff μ t (R ^ 2 / (s / A ^ 2)) / A ^ 2 = R := by
    rw [← div_mul_eq_mul_div]
    exact heq
  exact (div_eq_iff ha.ne').mp heq' |>.trans (mul_comm R (A ^ 2))

theorem scaleRA_unique (μ : PtNorm 1) {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (t R : ℝ)
    (hR : 0 < R) (h : s * secondDiff μ t (R ^ 2 / (A ^ 2 * s)) = R) : R = scaleRA μ A s t := by
  have ha : 0 < A ^ 2 := pow_pos hA _
  have harg : (R / A ^ 2) ^ 2 / (s / A ^ 2) = R ^ 2 / (A ^ 2 * s) := by
    field_simp [ha.ne', hs.ne']
  have heq : s / A ^ 2 * secondDiff μ t ((R / A ^ 2) ^ 2 / (s / A ^ 2)) = R / A ^ 2 := by
    rw [harg, div_mul_eq_mul_div, h]
  have hroot := scaleR_unique μ (div_pos hs ha) t (R / A ^ 2) (div_pos hR ha) heq
  change R = A ^ 2 * scaleR μ (s / A ^ 2) t
  rw [← hroot, mul_div_cancel₀ _ ha.ne']

theorem scaleRA_one (μ : PtNorm 1) (s t : ℝ) : scaleRA μ 1 s t = scaleR μ s t := by
  change (1 : ℝ) ^ 2 * scaleR μ (s / 1 ^ 2) t = scaleR μ s t
  rw [one_pow, div_one, one_mul]

private theorem scScale_secondDiff_div_mono (μ : PtNorm 1) (t : ℝ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) : secondDiff μ t u / u ≤ secondDiff μ t v / v := by
  have hv := hu.trans_le huv
  have hfactor : 1 ≤ v / u := (le_div_iff₀ hu).2 (by simpa only [one_mul] using huv)
  have h := secondDiff_div_le μ t hv.le hfactor
  rw [div_div_cancel₀ hv.ne', div_div_eq_mul_div] at h
  exact (div_le_iff₀ hu).2 (by simpa only [mul_div_assoc, mul_comm] using h)

private theorem scScale_ratio_mono (μ : PtNorm 1) {A s x y : ℝ} (hA : 0 < A) (hs : 0 < s)
    (t : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    s * secondDiff μ t (x ^ 2 / (A ^ 2 * s)) / x ≤
      s * secondDiff μ t (y ^ 2 / (A ^ 2 * s)) / y := by
  have ha : 0 < A ^ 2 := pow_pos hA _
  have hden := mul_pos ha hs
  have hy := hx.trans_le hxy
  have factor (z : ℝ) (hz : 0 < z) :
      s * secondDiff μ t (z ^ 2 / (A ^ 2 * s)) / z =
        z / A ^ 2 * (secondDiff μ t (z ^ 2 / (A ^ 2 * s)) / (z ^ 2 / (A ^ 2 * s))) := by
    field_simp [ha.ne', hs.ne', hz.ne']
  rw [factor x hx, factor y hy]
  have huv : x ^ 2 / (A ^ 2 * s) ≤ y ^ 2 / (A ^ 2 * s) := by
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hxy _) hden.le
  exact mul_le_mul (div_le_div_of_nonneg_right hxy ha.le)
    (scScale_secondDiff_div_mono μ t (div_pos (pow_pos hx _) hden) huv)
    (div_nonneg (secondDiff_nonneg μ t _) (div_nonneg (sq_nonneg _) hden.le))
    (div_nonneg hy.le ha.le)

theorem le_scaleRA_of_mul_secondDiff_le (μ : PtNorm 1) {A s R : ℝ} (hA : 0 < A) (hs : 0 < s)
    (t : ℝ) (hR : 0 < R) (h : s * secondDiff μ t (R ^ 2 / (A ^ 2 * s)) ≤ R) :
    R ≤ scaleRA μ A s t := by
  by_contra! hlt
  obtain ⟨hpos, heq⟩ := scaleRA_spec μ hA hs t
  have hratio := scScale_ratio_mono μ hA hs t hpos hlt.le
  rw [heq, div_self hpos.ne'] at hratio
  have hge := (le_div_iff₀ hR).1 hratio
  rw [one_mul] at hge
  exact hlt.ne (scaleRA_unique μ hA hs t R hR (le_antisymm h hge)).symm

theorem scaleRA_le_of_le_mul_secondDiff (μ : PtNorm 1) {A s R : ℝ} (hA : 0 < A) (hs : 0 < s)
    (t : ℝ) (hR : 0 < R) (h : R ≤ s * secondDiff μ t (R ^ 2 / (A ^ 2 * s))) :
    scaleRA μ A s t ≤ R := by
  by_contra! hlt
  obtain ⟨hpos, heq⟩ := scaleRA_spec μ hA hs t
  have hratio := scScale_ratio_mono μ hA hs t hR hlt.le
  rw [heq, div_self hpos.ne'] at hratio
  have hle := (div_le_iff₀ hR).1 hratio
  rw [one_mul] at hle
  exact hlt.ne (scaleRA_unique μ hA hs t R hR (le_antisymm hle h))

end FPPLattice

end
