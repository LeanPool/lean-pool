/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith

/-! The common transverse coordinate used at the two window cuts. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Rounding the prescribed height changes the physical transverse offset by at most half a unit. -/
theorem upper_anchor_rounding (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (c : ℤ)
    (y : ℝ) :
    |lineOffset t 0 (cutSite L c (upperAnchorHeight μ t r L d o c y) - siteVertex L d o) -
        y * scaleW μ r t| ≤ 1 / 2 := by
  let z := t * (((c - o.1 : ℤ) : ℝ) * L) + y * scaleW μ r t
  have he : lineOffset t 0 (cutSite L c (upperAnchorHeight μ t r L d o c y) - siteVertex L d o) -
        y * scaleW μ r t = (round z : ℝ) - z := by
    simp only [upperAnchorHeight, lineOffset, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub,
      Pi.sub_apply, add_sub_cancel_left, sub_zero, ← sub_mul, Int.cast_mul, Int.cast_natCast, z]
    ring
  rw [he, abs_sub_comm]
  exact abs_sub_round z

/-- The window anchor computed from its given physical height has the exact prescribed height. -/
theorem upper_window_anchor_exact (μ : PtNorm 1) (t r h b : ℝ) (L d : ℕ)
    (o : Site) (σ w : ℤ) (hw : w ∈ windowHeights t L d o r h b (scaleW μ r t) σ)
    (hW : 0 < scaleW μ r t) :
    let c := (o.1 : ℤ) + σ * ⌊h * r / L⌋₊
    let y := scaledY μ t (siteVertex L d o) r (cutSite L c w)
    |y| ≤ b ∧ upperAnchorHeight μ t r L d o c y = w := by
  dsimp only
  constructor
  · rw [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW]
    have he (c : ℤ) : lineOffset t 0 (cutSite L c w - siteVertex L d o) =
        relHeight t (siteVertex L d o) ((c : ℝ) * L, (w : ℝ)) := by
      simp only [lineOffset, relHeight, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply,
        sub_zero, ← sub_mul, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    rw [he]
    exact hw
  · exact upper_anchorHeight_scaledY μ t r L d o _ w hW.ne'

/-- The two rounded anchors at the same transverse coordinate have transverse displacement
at most one lattice unit. -/
theorem upper_same_height_displacement (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site)
    (a b : ℤ) (y : ℝ) :
    |lineOffset t 0 (cutSite L b (upperAnchorHeight μ t r L d o b y) -
      cutSite L a (upperAnchorHeight μ t r L d o a y))| ≤ 1 := by
  have ha := upper_anchor_rounding μ t r L d o a y
  have hb := upper_anchor_rounding μ t r L d o b y
  rw [abs_le] at ha hb ⊢
  let x := cutSite L a (upperAnchorHeight μ t r L d o a y)
  let z := cutSite L b (upperAnchorHeight μ t r L d o b y)
  let v := siteVertex L d o
  have hdiff : lineOffset t 0 (z - x) = lineOffset t 0 (z - v) - lineOffset t 0 (x - v) := by
    calc
      _ = lineOffset t 0 ((z - v) - (x - v)) := by rw [sub_sub_sub_cancel_right]
      _ = _ := (lineOffset_sub t 0 (x - v) (z - v)).symm
  change -(1 : ℝ) ≤ lineOffset t 0 (z - x) ∧ lineOffset t 0 (z - x) ≤ 1
  rw [hdiff]
  exact ⟨by linarith only [hb.1, ha.2], by linarith only [hb.2, ha.1]⟩

/-- The anchor's integer height translates by the vertical displacement of the base site. -/
theorem upper_anchor_translate (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o o' : Site)
    (c : ℤ) (y : ℝ) :
    upperAnchorHeight μ t r L d o' (c + ((o'.1 : ℤ) - o.1)) y =
    upperAnchorHeight μ t r L d o c y + (o'.2 - o.2) * d := by
  have he : c + ((o'.1 : ℤ) - o.1) - o'.1 = c - o.1 := by omega
  rw [upperAnchorHeight, he, upperAnchorHeight, sub_mul]
  omega

/-- Scaled cuts have the same relative integer offset at every base site. -/
theorem upper_scaledCut_translate (L : ℕ) (r : ℝ) (o o' : Site) (u : ℝ) :
    scaledCut L r o u + ((o'.1 : ℤ) - o.1) = scaledCut L r o' u := by
  simp only [scaledCut]
  omega

/-- The map from sample `f` to sample `e` is the difference of the two translations from the
reference coordinates of sample `false`. -/
theorem upper_siteShift_between (L d : ℕ) (o ō : Site) (e f : Bool) :
    siteShift L d (pairSite o ō f) (pairSite o ō e) =
      (if e then siteShift L d o ō else 0) - (if f then siteShift L d o ō else 0) := by
  cases e <;> cases f <;> ext j <;> simp [pairSite, siteShift, vtx, sub_mul, neg_sub]

end FPPCurvature
