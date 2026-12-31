/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Tangent support, the cost of rounding a chord, and the lower bound on the error scale. -/

public section

namespace FPPLattice

open CurvatureVariance Set

theorem powTree_tangent_pt2 (μ : PtNorm 1) (t a b : ℝ) :
    powTangent μ t (pt2 a b) = a * slopeCost μ t + deriv (slopeCost μ) t * (b - t * a) := rfl

theorem powTree_tangent_add (μ : PtNorm 1) (t : ℝ) (x y : Pt 1) :
    powTangent μ t (x + y) = powTangent μ t x + powTangent μ t y := by
  change (x.fst + y.fst) * slopeCost μ t + deriv (slopeCost μ) t *
    (x.snd 0 + y.snd 0 - t * (x.fst + y.fst)) = _
  unfold powTangent
  ring

theorem powTree_point_vtx_sub (a b k y : ℤ) :
    point (vtx b y) - point (vtx a k) = pt2 ((b : ℝ) - a) ((y : ℝ) - k) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl

theorem powTree_norm_pt2_of_pos (μ : PtNorm 1) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    μ.val (pt2 X Y) = X * slopeCost μ (Y / X) := by
  have he : X • pt2 1 (Y / X) = pt2 X Y := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change X * 1 = X
      ring
    · apply PiLp.ext
      intro i
      change X * (Y / X) = Y
      field_simp
  rw [← he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hX, slopeCost]

theorem powTree_abs_deriv_le (μ : PtNorm 1) (t : ℝ) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (apply_nonneg _ _)
  filter_upwards with s
  simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ s t

theorem powTree_slope_support (μ : PtNorm 1) {t : ℝ}
    (ht : DifferentiableAt ℝ (slopeCost μ) t) (v : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (v - t) ≤ slopeCost μ v := by
  have hc := slopeCost_convexOn μ
  rcases lt_trichotomy v t with h | rfl | h
  · have hs := hc.slope_le_deriv (mem_univ _) (mem_univ _) h ht
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  · have hs := hc.deriv_le_slope (mem_univ _) (mem_univ _) h ht
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- The nonrandom norm cost of a rounded step differs from its ideal tangent excess
by a bounded amount. The bound only uses the two coordinate discrepancies. -/
theorem powTree_rounded_tangent_excess (μ : PtNorm 1) {t v s X Y : ℝ}
    (ht : |t| ≤ 2) (hv : |v| ≤ 2) (hX : 0 < X) (hXs : |X - s| ≤ 1)
    (hY : |Y - X * v| ≤ 3) :
    μ.val (pt2 X Y) - powTangent μ t (pt2 X Y) ≤
      s * (slopeCost μ v - slopeCost μ t - deriv (slopeCost μ) t * (v - t)) +
        14 * μ.val (pt2 0 1) := by
  let M := μ.val (pt2 0 1)
  let p := deriv (slopeCost μ) t
  let e := slopeCost μ v - slopeCost μ t - p * (v - t)
  have he : |e| ≤ 8 * M := by
    change |slopeCost μ v - slopeCost μ t - p * (v - t)| ≤ _
    have hvt : |v - t| ≤ 4 := (abs_sub _ _).trans (by linarith only [ht, hv])
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₁ := (abs_slopeCost_sub_le μ v t).trans
      (mul_le_mul_of_nonneg_left hvt (apply_nonneg _ _))
    have h₂ := mul_le_mul (powTree_abs_deriv_le μ t) hvt (abs_nonneg _) (apply_nonneg _ _)
    change |slopeCost μ v - slopeCost μ t| + |p| * |v - t| ≤ 8 * M
    linarith only [h₁, h₂]
  have hnorm : X * (slopeCost μ (Y / X) - slopeCost μ v) ≤ M * 3 := by
    have hh := (le_abs_self _).trans (abs_slopeCost_sub_le μ (Y / X) v)
    have h := mul_le_mul_of_nonneg_left hh hX.le
    have hid : X * (Y / X - v) = Y - X * v := by field_simp
    rw [mul_left_comm X, show X * |Y / X - v| = |X * (Y / X - v)| by
      rw [abs_mul, abs_of_pos hX], hid] at h
    exact h.trans (mul_le_mul_of_nonneg_left hY (apply_nonneg _ _))
  have hp : -(p * (Y - X * v)) ≤ M * 3 := by
    calc
      _ ≤ |p * (Y - X * v)| := neg_le_abs _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul (powTree_abs_deriv_le μ t) hY (abs_nonneg _) (apply_nonneg _ _)
  have hround : (X - s) * e ≤ 8 * M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hXs he (abs_nonneg _) zero_le_one
  rw [powTree_norm_pt2_of_pos μ hX, powTree_tangent_pt2]
  change X * slopeCost μ (Y / X) - (X * slopeCost μ t + p * (Y - t * X)) ≤ s * e + 14 * M
  calc
    _ = X * (slopeCost μ (Y / X) - slopeCost μ v) - p * (Y - X * v) + (X - s) * e + s * e := by
      dsimp [e]
      ring
    _ ≤ _ := by linarith only [hnorm, hp, hround]

theorem powTree_boundary_slopes {n : ℕ} (hn : 1 ≤ n) {t w : ℝ} (ht : |t| ≤ 3 / 2)
    (hw : 0 ≤ w) (hwn : w ≤ n / 4) :
    |t - w / (2 * n)| ≤ 13 / 8 ∧ |t + w / (2 * n)| ≤ 13 / 8 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 ≤ w / (2 * n) := by positivity
  have hd' : w / (2 * n) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hwn]
  rw [← abs_of_nonneg hd] at hd'
  exact ⟨(abs_sub _ _).trans (by linarith only [ht, hd']),
    (abs_add_le ..).trans (by linarith only [ht, hd'])⟩

theorem powTree_error_scale_ge (μ : PtNorm 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t w : ℝ,
      |t| ≤ 3 / 2 → 0 ≤ w → w ≤ n / 4 → DifferentiableAt ℝ (slopeCost μ) t →
      c * (n : ℝ) ^ (1 / 10 : ℝ) ≤ powErrorScale μ n t w := by
  obtain ⟨c, _, hc, _, hB⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨c, hc, fun n hn t w ht hw hwn hd => ?_⟩
  let a := w / (2 * n)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hleft, hright⟩ := powTree_boundary_slopes hn ht hw hwn
  have hl := (hB (t - a) (hleft.trans (by norm_num)) 1 n le_rfl hn₁).1
  have hr := (hB (t + a) (hright.trans (by norm_num)) 1 n le_rfl hn₁).1
  simp only [one_pow, mul_one] at hl hr
  have hpos : 0 ≤ c * (n : ℝ) ^ (1 / 10 : ℝ) := by positivity
  have he : 0 ≤ slopeCost μ (t - a) - slopeCost μ t + deriv (slopeCost μ) t * a := by
    have hs := powTree_slope_support μ hd (t - a)
    rw [sub_sub_cancel_left, mul_neg] at hs
    linarith only [hs]
  unfold powErrorScale
  change _ ≤ (n : ℝ) * max
      (slopeCost μ (t - a) - slopeCost μ t + deriv (slopeCost μ) t * a)
      (slopeCost μ (t + a) - slopeCost μ t - deriv (slopeCost μ) t * a) +
    envelopeB μ (1 / 10) 1 n (t - a) + envelopeB μ (1 / 10) 1 n (t + a)
  exact (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) (he.trans (le_max_left ..)))).trans
    (le_add_of_nonneg_right (hpos.trans hr)) |>.trans' hl

end FPPLattice
