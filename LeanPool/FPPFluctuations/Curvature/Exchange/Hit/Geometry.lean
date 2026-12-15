/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Row-end heights in site coordinates and agreement of the two incoming curve indices
(pl:4822–4824). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The shift used in a row's prescription cancels on conversion to site coordinates. -/
theorem hit_channelHeight_add_rowShift (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site)
    (i : Fin 4) (v : Vertex 1) :
    channelHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) v +
      rowShift μ t L d r o i = scaledY μ t (siteVertex L d o) r v := by
  simp only [channelHeight, rowShift, scaledY, ← add_div, lineOffset, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, Int.cast_sub, sub_zero]
  congr 1
  ring

/-- Given an exact row cut, the local time differs from the site time by the row's start time. -/
theorem hit_scaledU_add_channelTime (r : ℝ) (L d : ℕ) (o : Site) (i : Fin 4) (v : Vertex 1)
    (hr : r ≠ 0) (hcut : (((rowCut L r o i - o.1 : ℤ) * L : ℤ) : ℝ) = rowStart i * r) :
    scaledU (siteVertex L d o) r v = rowStart i + channelTime L r (rowCut L r o i) v := by
  calc
    _ = ((((rowCut L r o i - o.1 : ℤ) * L : ℤ) : ℝ) / r) +
        channelTime L r (rowCut L r o i) v := by
      simp only [scaledU, channelTime, siteVertex, cutSite, vtx, ← add_div, Int.cast_mul,
        Int.cast_sub, Int.cast_natCast]
      congr 1
      ring
    _ = _ := by rw [hcut, mul_div_cancel_right₀ _ hr]

/-- Closeness to a prescribed curve holds in the common site coordinates. -/
theorem hit_row_height_close (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site)
    (i : Fin 4) (v : Vertex 1) (y ε : ℝ)
    (h : |channelHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) v -
      (y - rowShift μ t L d r o i)| ≤ ε) :
    |scaledY μ t (siteVertex L d o) r v - y| ≤ ε := by
  rw [← hit_channelHeight_add_rowShift μ t r L d o i v]
  rwa [show channelHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) v +
      rowShift μ t L d r o i - y =
      channelHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) v -
        (y - rowShift μ t L d r o i) by ring]

private theorem hit_abs_lerp_le {a b s M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : |lerp a b s| ≤ M := by
  have he : lerp a b s = (1 - s) * a + s * b := by unfold lerp; ring
  rw [he, abs_le]
  obtain ⟨ha₀, ha₁⟩ := abs_le.mp ha
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  have h₀ := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha₁)
  have h₁ := mul_nonneg hs (sub_nonneg.mpr hb₁)
  have h₂ := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha₀)
  have h₃ := mul_nonneg hs (sub_nonneg.mpr hb₀)
  constructor <;> nlinarith only [h₀, h₁, h₂, h₃]

/-- On the time interval of a prescribed row, the height of every close vertex is bounded by the
largest of the two witness heights plus the prescription tolerance. -/
theorem hit_row_height_bound (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (i : Fin 4)
    (v : Vertex 1) (a b s M ε : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : |channelHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) v -
      (lerp a b s - rowShift μ t L d r o i)| ≤ ε) :
    |scaledY μ t (siteVertex L d o) r v| ≤ M + ε := by
  have he := hit_row_height_close μ t r L d o i v _ _ h
  have hh := abs_add_le (scaledY μ t (siteVertex L d o) r v - lerp a b s) (lerp a b s)
  rw [sub_add_cancel] at hh
  exact hh.trans (by linarith only [he, hit_abs_lerp_le ha hb hs hs'])

/-- If the gap across time −1 has transverse oscillation less than one and the row errors total
less than one, the incoming curves use the same side of the site. -/
theorem hit_incoming_index_eq {l l' : Fin 2} {y z E E' : ℝ}
    (hy : |y - sideHeight (clsOf l)| ≤ E) (hz : |z - sideHeight (clsOf l')| ≤ E')
    (hgap : |z - y| < 1) (herr : E + E' ≤ 1) : l = l' := by
  fin_cases l <;> fin_cases l'
  · rfl
  · norm_num [clsOf, sideHeight] at hy hz
    have hg := (abs_lt.mp hgap).2
    linarith only [(abs_le.mp hy).2, (abs_le.mp hz).1, hg, herr]
  · norm_num [clsOf, sideHeight] at hy hz
    have hg := (abs_lt.mp hgap).1
    linarith only [(abs_le.mp hy).1, (abs_le.mp hz).2, hg, herr]
  · rfl

/-- Near the end of row 0 the interpolated height is close to the common side height. -/
theorem hit_incoming_left_endpoint {y a ε M : ℝ} (l : Fin 2)
    (hy : |y - sideHeight (clsOf l)| ≤ M) (ha : 1 - ε ≤ a) (ha' : a ≤ 1) :
    |lerp y (sideHeight (clsOf l)) a - sideHeight (clsOf l)| ≤ ε * M := by
  rw [show lerp y (sideHeight (clsOf l)) a - sideHeight (clsOf l) =
    (1 - a) * (y - sideHeight (clsOf l)) by unfold lerp; ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr ha')]
  exact mul_le_mul (by linarith only [ha]) hy (abs_nonneg _) (by linarith only [ha, ha'])

/-- Near the start of row 1 the interpolated height is close to its side height at time −1. -/
theorem hit_incoming_right_endpoint {y a ε M : ℝ} (l : Fin 2)
    (hy : |y - sideHeight (clsOf l)| ≤ M) (ha : 0 ≤ a) (ha' : a ≤ ε) :
    |lerp (sideHeight (clsOf l)) y (2 * a) - sideHeight (clsOf l)| ≤ 2 * ε * M := by
  rw [show lerp (sideHeight (clsOf l)) y (2 * a) - sideHeight (clsOf l) =
    (2 * a) * (y - sideHeight (clsOf l)) by unfold lerp; ring,
    abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith only [ha']) hy (abs_nonneg _) (by linarith only [ha, ha'])

end FPPCurvature
