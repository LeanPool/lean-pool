/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for the reduced slope cost

The reduced cost is convex and takes the prescribed values at the origin and
both endpoints of the unit interval. The chord inequalities then give
`intrinsic.tex`, equation `normbound`.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem reducedSlopeCost_convexOn (μ : PtNorm 1) (t u : ℝ)
    (hd : 0 < secondDiff μ t u) : ConvexOn ℝ univ (reducedSlopeCost μ t u) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have harg : a * (t + u * x) + b * (t + u * y) = t + u * (a * x + b * y) := calc
    _ = (a + b) * t + u * (a * x + b * y) := by ring
    _ = _ := by rw [hab, one_mul]
  have hg := (slopeCost_convexOn μ).2 (mem_univ (t + u * x)) (mem_univ (t + u * y))
    ha hb hab
  simp only [smul_eq_mul, harg] at hg
  have hbase := congrArg (· * slopeCost μ t) hab
  simp only [add_mul, one_mul] at hbase
  simp only [smul_eq_mul, reducedSlopeCost, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [hg, hbase]

private theorem reducedSlopeCost_endpoints (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u)
    (hd : 0 < secondDiff μ t u) :
    reducedSlopeCost μ t u 0 = 0 ∧ reducedSlopeCost μ t u 1 = 1 ∧
      reducedSlopeCost μ t u (-1) = 1 := by
  have hp : symmSecant μ t u * u = (slopeCost μ (t + u) - slopeCost μ (t - u)) / 2 := by
    rw [symmSecant, div_mul_eq_mul_div, mul_comm 2 u, ← div_div, mul_div_cancel_right₀ _ hu.ne']
  refine ⟨?_, ?_, ?_⟩
  · simp only [reducedSlopeCost, mul_zero, add_zero, sub_self, zero_div]
  · rw [reducedSlopeCost, mul_one, hp, div_eq_iff hd.ne', one_mul, secondDiff]
    ring
  · rw [reducedSlopeCost, mul_neg, mul_one, ← sub_eq_add_neg, mul_neg, hp,
      div_eq_iff hd.ne', one_mul, secondDiff]
    ring

private theorem convex_reduced_ray_bounds {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hzero : f 0 = 0) (e : ℝ) (he : f e = 1) (he' : f (-e) = 1) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → |f (e * x)| ≤ x) ∧
      ∀ x : ℝ, 1 ≤ x → x ≤ f (e * x) := by
  have hscale (y : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
      f (a * y) ≤ a * f y := by
    have h := hf.2 (mem_univ y) (mem_univ (0 : ℝ)) ha (sub_nonneg.mpr ha') (by ring)
    simpa only [smul_eq_mul, mul_zero, add_zero, hzero] using h
  constructor
  · intro x hx hx'
    have hupper := hscale e hx hx'
    rw [he, mul_one, mul_comm x e] at hupper
    have hpos : 0 < 1 + x := by linarith only [hx]
    have hsum : 1 / (1 + x) + x / (1 + x) = 1 := by
      rw [← add_div, div_self hpos.ne']
    have h := hf.2 (mem_univ (e * x)) (mem_univ (-e)) (div_nonneg zero_le_one hpos.le)
      (div_nonneg hx hpos.le) hsum
    have harg : 1 / (1 + x) * (e * x) + x / (1 + x) * -e = 0 := by
      field_simp
      ring
    simp only [smul_eq_mul, harg, hzero, he', mul_one] at h
    rw [div_mul_eq_mul_div, one_mul, ← add_div] at h
    exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ hpos).1 h], hupper⟩
  · intro x hx
    have hpos := zero_lt_one.trans_le hx
    have h := hscale (e * x) (one_div_nonneg.mpr hpos.le) ((div_le_one hpos).2 hx)
    rw [show 1 / x * (e * x) = e by field_simp, he, one_div_mul_eq_div] at h
    simpa only [one_mul] using (le_div_iff₀ hpos).mp h

/-- intrinsic.tex l.212–218, eq. `normbound`, for the reduced slope cost. -/
theorem reducedSlopeCost_bounds (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u)
    (hd : 0 < secondDiff μ t u) :
    reducedSlopeCost μ t u 0 = 0 ∧ reducedSlopeCost μ t u 1 = 1 ∧
      reducedSlopeCost μ t u (-1) = 1 ∧
      (∀ v : ℝ, |v| ≤ 1 → |reducedSlopeCost μ t u v| ≤ |v|) ∧
      (∀ v : ℝ, 1 ≤ |v| → |v| ≤ reducedSlopeCost μ t u v) ∧
      ∀ v : ℝ, |v| - 2 ≤ reducedSlopeCost μ t u v := by
  obtain ⟨hzero, hone, hneg⟩ := reducedSlopeCost_endpoints μ hu hd
  have hf := reducedSlopeCost_convexOn μ t u hd
  have hright := convex_reduced_ray_bounds hf hzero 1 hone hneg
  have hleft := convex_reduced_ray_bounds hf hzero (-1) hneg (by simpa only [neg_neg] using hone)
  have hsmall (v : ℝ) (hv : |v| ≤ 1) : |reducedSlopeCost μ t u v| ≤ |v| := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at hv ⊢
      simpa only [one_mul] using hright.1 v h hv
    · rw [abs_of_nonpos h] at hv ⊢
      simpa only [neg_one_mul, neg_neg] using hleft.1 (-v) (neg_nonneg.mpr h) hv
  have hlarge (v : ℝ) (hv : 1 ≤ |v|) : |v| ≤ reducedSlopeCost μ t u v := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at hv ⊢
      simpa only [one_mul] using hright.2 v hv
    · rw [abs_of_nonpos h] at hv ⊢
      simpa only [neg_one_mul, neg_neg] using hleft.2 (-v) hv
  refine ⟨hzero, hone, hneg, hsmall, hlarge, fun v => ?_⟩
  rcases le_total |v| 1 with h | h
  · have hl := (abs_le.mp (hsmall v h)).1
    linarith only [hl, h]
  · linarith only [hlarge v h]

end FPPLattice
