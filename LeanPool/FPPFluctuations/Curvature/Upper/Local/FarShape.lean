/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The strict vertical gap controls large transverse displacements (pl:1046–1050). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

theorem upper_local_far_norm_form (μ : PtNorm 1) (σ : ℤ) {t p κ s d : ℝ} (hs : 0 ≤ s)
    (hstrict : |upperForm μ t p (point (corVtx σ 0 1))| ≤ corVertical μ σ - κ) :
    κ * |d| - 2 * s * slopeCost μ t ≤
      μ.val (pt2 (s - σ * d) (t * s + d)) - upperForm μ t p (pt2 (s - σ * d) (t * s + d)) := by
  let V := pt2 (-(σ : ℝ)) 1
  let A := pt2 1 t
  have hV : point (corVtx σ 0 1) = V := by
    rw [upper_local_point_eq]
    simp [V, corVtx, vtx]
  have hgap : |upperForm μ t p V| ≤ μ.val V - κ := by
    simpa only [corVertical, hV] using hstrict
  have htri := map_add_le_add μ.val (s • A + d • V) (-(s • A))
  rw [show s • A + d • V + -(s • A) = d • V by abel, map_neg_eq_map, map_smul_eq_mul,
    map_smul_eq_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs] at htri
  have hform : upperForm μ t p (pt2 (s - σ * d) (t * s + d)) =
      s * slopeCost μ t + d * upperForm μ t p V := by
    change (slopeCost μ t - t * p) * (s - σ * d) + p * (t * s + d) =
      s * slopeCost μ t + d * ((slopeCost μ t - t * p) * (-(σ : ℝ)) + p * 1)
    ring
  have hd : d * upperForm μ t p V ≤ |d| * (μ.val V - κ) := calc
    _ ≤ |d * upperForm μ t p V| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
  rw [hform, upper_local_pt2_decompose]
  change |d| * μ.val V ≤ μ.val (s • A + d • V) + s * slopeCost μ t at htri
  change _ ≤ μ.val (s • A + d • V) - _
  linarith only [htri, hd, show |d| * (μ.val V - κ) = |d| * μ.val V - κ * |d| by ring]

private theorem upper_local_slope_bound (μ : PtNorm 1) {t : ℝ} (ht : |t| ≤ 1) :
    slopeCost μ t ≤ slopeCost μ 0 + μ.val (pt2 0 1) := by
  have h := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
    (abs_slopeCost_sub_le μ t 0)
  rw [sub_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left ht (apply_nonneg μ.val (pt2 0 1))]

theorem upper_local_far_scale (μ : PtNorm 1) {H κ : ℝ} (hH : 0 < H) (hκ : 0 < κ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (σ : ℤ) {t p n w : ℝ}, 0 < n → 0 < w →
      |(σ : ℝ)| ≤ 1 → 1 ≤ 1 + σ * t → |t| ≤ 1 →
      (|upperForm μ t p (point (corVtx σ 0 1))| ≤ corVertical μ σ - κ) →
      ∀ o q₁ q₂ : Vertex 1,
      -H ≤ upperAdaptedR σ n t (q₁ - o) →
      upperAdaptedR σ n t (q₁ - o) ≤ upperAdaptedR σ n t (q₂ - o) →
      upperAdaptedR σ n t (q₂ - o) ≤ H →
      let d := (w / (1 + σ * t)) *
        (upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o))
      T * n < |d| →
      κ / 4 * (n + |d|) ≤ μ.val (point (q₂ - q₁)) - upperForm μ t p (point (q₂ - q₁)) ∧
        ‖point (q₂ - q₁)‖ ≤ (4 * H + 2) * (n + |d|) ∧ q₁ ≠ q₂ := by
  let M := slopeCost μ 0 + μ.val (pt2 0 1)
  have hM : 0 ≤ M := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  let T := 1 + 8 * H * M / κ
  refine ⟨T, le_add_of_nonneg_right (by positivity), ?_⟩
  intro σ t p n w hn hw hσ hlam ht hstrict o q₁ q₂ h₁ h₁₂ h₂ d hfar
  let s := n * (upperAdaptedR σ n t (q₂ - o) - upperAdaptedR σ n t (q₁ - o))
  have hs : 0 ≤ s := mul_nonneg hn.le (sub_nonneg.mpr h₁₂)
  have hs' : s ≤ 2 * H * n := by
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_left (show
      upperAdaptedR σ n t (q₂ - o) - upperAdaptedR σ n t (q₁ - o) ≤ 2 * H by
        linarith only [h₁, h₂]) hn.le]
  have hlam₀ := zero_lt_one.trans_le hlam
  obtain ⟨hx₁, hy₁⟩ := upper_local_coordinates σ hn.ne' hw.ne' hlam₀.ne' (q₁ - o)
  obtain ⟨hx₂, hy₂⟩ := upper_local_coordinates σ hn.ne' hw.ne' hlam₀.ne' (q₂ - o)
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub] at hx₁ hy₁ hx₂ hy₂
  have hx : ((q₂ - q₁).1 : ℝ) = s - σ * d := by
    simp only [Prod.fst_sub, Int.cast_sub]
    dsimp only [s, d]
    linear_combination hx₂ - hx₁
  have hy : ((q₂ - q₁).2 0 : ℝ) = t * s + d := by
    simp only [Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    dsimp only [s, d]
    linear_combination hy₂ - hy₁
  have hpt : point (q₂ - q₁) = pt2 (s - σ * d) (t * s + d) := by
    rw [upper_local_point_eq, hx, hy]
  have hbig : n < |d| := lt_of_le_of_lt (by
    dsimp [T]
    nlinarith only [mul_nonneg (show 0 ≤ 8 * H * M / κ by positivity) hn.le]) hfar
  have hgap := upper_local_far_norm_form μ σ hs hstrict (d := d)
  have hprod : 2 * s * slopeCost μ t ≤ 4 * H * M * n := by
    have h := mul_le_mul hs' (upper_local_slope_bound μ ht) (apply_nonneg _ _) (by positivity)
    change s * slopeCost μ t ≤ 2 * H * n * M at h
    linarith only [h, show 4 * H * M * n = 2 * (2 * H * n * M) by ring]
  have hprod' : 4 * H * M * n ≤ κ / 2 * |d| := by
    have h := mul_le_mul_of_nonneg_left hfar.le (show 0 ≤ κ / 2 by positivity)
    have hEq : κ / 2 * (T * n) = κ / 2 * n + 4 * H * M * n := by
      dsimp [T]
      field_simp
      ring
    rw [hEq] at h
    linarith only [h, mul_nonneg (show 0 ≤ κ / 2 by positivity) hn.le]
  refine ⟨by rw [hpt]; linarith only [hgap, hprod, hprod',
    mul_le_mul_of_nonneg_left hbig.le (show 0 ≤ κ / 4 by positivity)], ?_, ?_⟩
  · have he : vtx (q₂ - q₁).1 ((q₂ - q₁).2 0) = q₂ - q₁ := by
      apply Prod.ext
      · rfl
      · ext i
        fin_cases i
        rfl
    have hnorm := reg_vtx_norm_sub_le 0 (q₂ - q₁).1 0 ((q₂ - q₁).2 0)
    rw [he, show vtx 0 0 = 0 by rfl, point_zero, sub_zero, Int.cast_zero, sub_zero, sub_zero,
      hx, hy] at hnorm
    have hxd := abs_sub s ((σ : ℝ) * d)
    have hyd := abs_add_le (t * s) d
    rw [abs_mul (σ : ℝ) d, abs_of_nonneg hs] at hxd
    rw [abs_mul, abs_of_nonneg hs] at hyd
    have hσd := mul_le_mul_of_nonneg_right hσ (abs_nonneg d)
    have hts := mul_le_mul_of_nonneg_right ht hs
    have hn' := mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) hn.le
    have hd' := mul_nonneg (show 0 ≤ 4 * H by positivity) (abs_nonneg d)
    linarith only [hnorm, hxd, hyd, hσd, hts, hs', hn', hd', show
      (4 * H + 2) * (n + |d|) = 2 * (2 * H * n) + 2 * n + 4 * H * |d| + 2 * |d| from by ring]
  · intro he
    have hd : d = 0 := by simp [d, he]
    linarith only [hbig, hn, show |d| = 0 from by rw [hd, abs_zero]]

end FPPCurvature
