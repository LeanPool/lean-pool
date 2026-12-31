/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Face
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Quantitative placement of the band above the incoming route and inside the strip
(pl:1475–1479). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- An incoming displacement normalized by its support projection belongs to the approximate face.
-/
theorem side_incoming_below {μ : PtNorm 1} {q v W : Pt 1} {θ S : ℝ} (hθ : 0 ≤ θ)
    (hS : 0 < S) (hξ : inner ℝ q W ≤ -(S / 2))
    (hgap : μ.val (-W) - inner ℝ q (-W) ≤ θ * S)
    (hmin : ∀ u : Pt 1, μ.val u ≤ 1 + 2 * θ → inner ℝ q u = 1 →
      inner ℝ (ccwNormal q) v ≤ inner ℝ (ccwNormal q) u) :
    inner ℝ (ccwNormal q) W ≤ inner ℝ q W * inner ℝ (ccwNormal q) v := by
  let t := -(inner ℝ q W)
  have htS : S / 2 ≤ t := by dsimp only [t]; linarith only [hξ]
  have ht : 0 < t := (by positivity : 0 < S / 2).trans_le htS
  have he : inner ℝ q (-W) = t := inner_neg_right _ _
  have hu : μ.val (t⁻¹ • (-W)) ≤ 1 + 2 * θ := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul]
    apply (div_le_iff₀ ht).mpr
    rw [he] at hgap
    linarith only [hgap, mul_le_mul_of_nonneg_left htS (show 0 ≤ 2 * θ by positivity)]
  have hqu : inner ℝ q (t⁻¹ • (-W)) = 1 := by
    rw [real_inner_smul_right, he, inv_mul_cancel₀ ht.ne']
  have hb := mul_le_mul_of_nonneg_left (hmin _ hu hqu) ht.le
  rw [real_inner_smul_right, inner_neg_right, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hb
  calc
    _ ≤ -(t * inner ℝ (ccwNormal q) v) := by linarith only [hb]
    _ = _ := by dsimp only [t]; ring

/-- The band has bounded radius and a positive transverse margin at its own projection. -/
theorem side_band_bounds {z x : Vertex 1} {q v : Pt 1} {S δ B : ℝ}
    (hq : q ≠ 0) (hv : inner ℝ q v = 1) (hB : 1 ≤ B) (hvB : ‖v‖ ≤ B)
    (hS : 0 ≤ S) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ detourBand z q v S δ) :
    ‖point x - point z‖ ≤ 5 * B * S ∧
    (-(9 / 4) * S ≤ inner ℝ q (point x - point z) ∧
      inner ℝ q (point x - point z) ≤ -(3 / 4) * S) ∧
    δ * S / 2 ≤ inner ℝ (ccwNormal q) (point x - point z) -
      inner ℝ q (point x - point z) * inner ℝ (ccwNormal q) v := by
  obtain ⟨s, d, hs, hs', hd, hd', he⟩ := hx
  have hν := side_norm_ccwNormal hq
  have hξ : inner ℝ q (point x - point z) = -(s * S) := by
    rw [he, real_inner_smul_right, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, hv, side_inner_ccwNormal]
    ring
  have hη : inner ℝ (ccwNormal q) (point x - point z) =
      -(s * S) * inner ℝ (ccwNormal q) v + d * S := by
    rw [he, real_inner_smul_right, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
    ring
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have h := norm_add_le (-(s • v)) (d • ccwNormal q)
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hs]),
      Real.norm_of_nonneg (by linarith only [hd, hδ]), hν] at h
    rw [he, norm_smul, Real.norm_of_nonneg hS]
    have hb : s * ‖v‖ + d * 1 ≤ 5 * B := by
      have hh := mul_le_mul hs' hvB (norm_nonneg v) (show 0 ≤ (9 / 4 : ℝ) by norm_num)
      linarith only [hh, hd', hδ', hB]
    calc
      _ ≤ S * (5 * B) := mul_le_mul_of_nonneg_left (h.trans hb) hS
      _ = _ := by ring
  · rw [hξ]
    linarith only [mul_le_mul_of_nonneg_right hs' hS]
  · rw [hξ]
    linarith only [mul_le_mul_of_nonneg_right hs hS]
  · rw [hη, hξ]
    linarith only [mul_le_mul_of_nonneg_right hd hS]

/-- Initial-face distance and the terminal forward margin keep the band in the strip. -/
theorem side_band_inStrip {n : ℕ} {z x : Vertex 1} {q v : Pt 1} {S δ B Λ b : ℝ}
    (hz : InStrip 0 n z) (hS : 0 < S) (hb : 0 < b) (hδ : 0 < δ) (hδb : δ ≤ b / 4)
    (hq : q ≠ 0) (hB : ‖point x - point z‖ ≤ 5 * B * S)
    (hleft : 5 * B * S ≤ (z.1 : ℝ)) (hΛ : 5 * B ≤ Λ)
    (hforward : (n : ℝ) - z.1 ≤ Λ * S → b ≤ v.fst)
    (hx : x ∈ detourBand z q v S δ) : InStrip 0 n x := by
  have hcoord : |(x.1 : ℝ) - z.1| ≤ 5 * B * S :=
    (stripCompare_abs_fst_le_norm (point x - point z)).trans hB
  have hleft' : (0 : ℝ) ≤ x.1 := by linarith only [(abs_le.mp hcoord).1, hleft]
  refine ⟨by exact_mod_cast hleft', ?_⟩
  by_cases hn : (n : ℝ) - z.1 ≤ Λ * S
  · obtain ⟨s, d, hs, _, hd, hd', he⟩ := hx
    have hc := congrArg (fun w : Pt 1 => w.fst) he
    change (x.1 : ℝ) - z.1 = S * (-(s * v.fst) + d * (ccwNormal q).fst) at hc
    have hν := (le_abs_self _).trans (stripCompare_abs_fst_le_norm (ccwNormal q))
    rw [side_norm_ccwNormal hq] at hν
    have hv := hforward hn
    have hsv := mul_le_mul hs hv hb.le (show 0 ≤ s by linarith only [hs])
    have hdn := mul_le_mul_of_nonneg_left hν (show 0 ≤ d by linarith only [hd, hδ])
    have hdiff : (x.1 : ℝ) - z.1 ≤ 0 := by
      rw [hc]
      exact mul_nonpos_of_nonneg_of_nonpos hS.le (by linarith only [hsv, hdn, hd', hδb, hb])
    have hz' : (z.1 : ℝ) ≤ n := by exact_mod_cast hz.2
    have hx' : (x.1 : ℝ) ≤ n := by linarith only [hdiff, hz']
    exact_mod_cast hx'
  · have hx' : (x.1 : ℝ) ≤ n := by
      linarith only [(abs_le.mp hcoord).2, le_of_not_ge hn, mul_le_mul_of_nonneg_right hΛ hS.le]
    exact_mod_cast hx'

end FPPCurvature
