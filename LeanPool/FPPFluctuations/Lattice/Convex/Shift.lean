/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing second differences at shifted slopes

Subtract a supporting line at the original slope. Convexity compares the
resulting remainders along each ray from that slope, as in the proof of
`scales.tex`, equation `shiftf`.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem convex_slopeCost_support (μ : PtNorm 1) (t : ℝ) :
    ∃ b : ℝ, ∀ v : ℝ, 0 ≤ slopeCost μ (t + v) - slopeCost μ t - b * v := by
  have hc := slopeCost_convexOn μ
  have ht : t ∈ interior (univ : Set ℝ) := by rw [interior_univ]; exact mem_univ t
  refine ⟨derivWithin (slopeCost μ) (Ioi t) t, fun v => ?_⟩
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hvt : t + v < t := by linarith only [hv]
    have hs := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ _) ht hvt).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hvt)] at hs
    linarith only [hs]
  · simp only [add_zero, sub_self, mul_zero, le_refl]
  · have htv : t < t + v := by linarith only [hv]
    have hs := hc.rightDeriv_le_slope_of_mem_interior ht (mem_univ _) htv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htv)] at hs
    linarith only [hs]

private theorem convex_remainder_le_smul {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hzero : f 0 = 0) (v : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    f (a * v) ≤ a * f v := by
  have h := hf.2 (mem_univ v) (mem_univ (0 : ℝ)) ha (sub_nonneg.mpr ha') (by ring)
  simpa only [smul_eq_mul, mul_zero, add_zero, hzero] using h

/-- scales.tex eq. `shiftf`: `d_{t'}(u) ≥ (2/3) d_t(u − D)`, `D = |t' − t|`, `u ≥ 5D`. -/
theorem two_thirds_mul_secondDiff_le (μ : PtNorm 1) {t t' u : ℝ} (hu : 5 * |t' - t| ≤ u) :
    2 / 3 * secondDiff μ t (u - |t' - t|) ≤ secondDiff μ t' u := by
  let δ := t' - t
  have hD : 0 ≤ |δ| := abs_nonneg _
  change 5 * |δ| ≤ u at hu
  rcases eq_or_lt_of_le (show 0 ≤ u by linarith only [hD, hu]) with hzero | hup
  · have hδ : δ = 0 := abs_eq_zero.mp (by linarith only [hzero, hu, hD])
    have ht' : t' = t := sub_eq_zero.mp hδ
    rw [← hzero, ht', sub_self, abs_zero, sub_zero, secondDiff_zero_right, mul_zero]
  let a := u - |δ|
  have ha : 0 < a := by
    dsimp [a]
    linarith only [hu, hD, hup]
  have hplus : a ≤ δ + u := by
    dsimp [a]
    linarith only [neg_abs_le δ]
  have hminus : a ≤ u - δ := by
    dsimp [a]
    linarith only [le_abs_self δ]
  obtain ⟨b, hb⟩ := convex_slopeCost_support μ t
  let f := fun v : ℝ => slopeCost μ (t + v) - slopeCost μ t - b * v
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ c d hc hd hcd
    have hg := (slopeCost_convexOn μ).2 (mem_univ (t + x)) (mem_univ (t + y)) hc hd hcd
    have harg : c * (t + x) + d * (t + y) = t + (c * x + d * y) := calc
      _ = (c + d) * t + (c * x + d * y) := by ring
      _ = _ := by rw [hcd, one_mul]
    have hconst := congrArg (· * slopeCost μ t) hcd
    simp only [add_mul, one_mul] at hconst
    simp only [smul_eq_mul, harg] at hg
    simp only [f, smul_eq_mul]
    linarith only [hg, hconst]
  have hfzero : f 0 = 0 := by simp only [f, add_zero, sub_self, mul_zero]
  -- Either sign of the ray can be used. The parameter is a nonnegative distance.
  have hray (sign : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
      f (sign * x) ≤ (x / y) * f (sign * y) := by
    have h := convex_remainder_le_smul hf hfzero (sign * y)
      (div_nonneg hx hy.le) ((div_le_one hy).2 hxy)
    rwa [show x / y * (sign * y) = sign * x by field_simp] at h
  have hleft : f (-a) ≤ f (δ - u) := by
    have hy := ha.trans_le hminus
    have h := hray (-1) ha.le hy hminus
    simp only [neg_one_mul, neg_sub] at h
    exact h.trans (mul_le_of_le_one_left (hb _) ((div_le_one hy).2 hminus))
  have hright : f a ≤ f (δ + u) := by
    have hy := ha.trans_le hplus
    have h := hray 1 ha.le hy hplus
    simp only [one_mul] at h
    exact h.trans (mul_le_of_le_one_left (hb _) ((div_le_one hy).2 hplus))
  have hcenter : 6 * f δ ≤ f (δ - u) + f (δ + u) := by
    rcases le_total 0 δ with hδ | hδ
    · have hδu : 6 * δ ≤ δ + u := by
        rw [abs_of_nonneg hδ] at hu
        linarith only [hu]
      have hy := ha.trans_le hplus
      have h := hray 1 hδ hy (by linarith only [hδu, hδ])
      simp only [one_mul] at h
      have hratio : δ / (δ + u) ≤ 1 / 6 := (div_le_iff₀ hy).2 (by linarith only [hδu])
      have hbound := h.trans (mul_le_mul_of_nonneg_right hratio (hb (δ + u)))
      have hlo : 0 ≤ f (δ - u) := hb _
      linarith only [hbound, hlo]
    · have hδu : 6 * (-δ) ≤ u - δ := by
        rw [abs_of_nonpos hδ] at hu
        linarith only [hu]
      have hy := ha.trans_le hminus
      have h := hray (-1) (neg_nonneg.mpr hδ) hy (by linarith only [hδu, hδ])
      simp only [neg_one_mul, neg_neg, neg_sub] at h
      have hratio : (-δ) / (u - δ) ≤ 1 / 6 := (div_le_iff₀ hy).2 (by linarith only [hδu])
      have hbound := h.trans (mul_le_mul_of_nonneg_right hratio (hb (δ - u)))
      have hlo : 0 ≤ f (δ + u) := hb _
      linarith only [hbound, hlo]
  have horiginal : 2 * secondDiff μ t a = f (-a) + f a := by
    simp only [secondDiff, f, sub_eq_add_neg]
    ring
  have hshifted : 2 * secondDiff μ t' u = f (δ - u) + f (δ + u) - 2 * f δ := by
    have h₀ : t + δ = t' := by dsimp [δ]; ring
    simp only [secondDiff, f, ← add_sub_assoc, ← add_assoc, h₀]
    ring
  change 2 / 3 * secondDiff μ t a ≤ secondDiff μ t' u
  linarith only [horiginal, hshifted, hcenter, hleft, hright]

end FPPLattice
