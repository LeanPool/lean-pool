/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import Mathlib.Tactic.Linarith

/-! Window membership and interior cut bounds in either sample's coordinates (pl:4639, 4869). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- Transverse window membership is equivalent to a scaled height bound when the width scale is
positive. -/
theorem splice_window_iff_scaledY (μ : PtNorm 1) (t r h b : ℝ) (L d : ℕ) (o : Site)
    (σ w : ℤ) (hW : 0 < scaleW μ r t) :
    w ∈ windowHeights t L d o r h b (scaleW μ r t) σ ↔
      |scaledY μ t (siteVertex L d o) r
        (cutSite L ((o.1 : ℤ) + σ * ⌊h * r / L⌋₊) w)| ≤ b := by
  rw [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW]
  change |relHeight t (siteVertex L d o)
    (((((o.1 : ℤ) + σ * ⌊h * r / L⌋₊ : ℤ) : ℝ) * L), (w : ℝ))| ≤
      b * scaleW μ r t ↔ _
  simp only [lineOffset, relHeight, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_sub]

/-- Passing between samples translates a window height by the difference of the site heights. -/
theorem splice_window_translate (t r h b W : ℝ) (L d : ℕ) (o o' : Site) (σ w : ℤ) :
    w ∈ windowHeights t L d o r h b W σ ↔
      w + (o'.2 - o.2) * d ∈ windowHeights t L d o' r h b W σ := by
  have hoffset (s : Site) (y : ℤ) :
      relHeight t (siteVertex L d s)
        (((((s.1 : ℤ) + σ * ⌊h * r / L⌋₊ : ℤ) : ℝ) * L), (y : ℝ)) =
        (y : ℝ) - (s.2 : ℝ) * d - t * ((σ : ℝ) * (⌊h * r / L⌋₊ : ℕ) * L) := by
    simp only [relHeight, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    ring
  unfold windowHeights
  simp only [mem_ofPred_eq]
  rw [hoffset, hoffset]
  have he : ((w + (o'.2 - o.2) * d : ℤ) : ℝ) - (o'.2 : ℝ) * d = (w : ℝ) - (o.2 : ℝ) * d := by
    push_cast
    ring
  rw [he]

/-- The window indices are interior, so the array attainment hypotheses apply at both cuts. -/
theorem splice_window_cut_bounds {L m : ℕ} (hL : 0 < L) (o : Site) {r h : ℝ}
    (hr : (L : ℝ) ≤ r) (hh : 0 ≤ h) (hh' : h ≤ 1) (hs : 1 ≤ ⌊h * r / L⌋₊)
    (ha : 8 * r ≤ (o.1 : ℝ) * L) (hb : (o.1 : ℝ) * L + 8 * r ≤ (m : ℝ) * L) :
    1 ≤ o.1 - ⌊h * r / L⌋₊ ∧ o.1 - ⌊h * r / L⌋₊ < o.1 ∧
      o.1 < o.1 + ⌊h * r / L⌋₊ ∧ o.1 + ⌊h * r / L⌋₊ ≤ m := by
  let s := ⌊h * r / L⌋₊
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hr' : 0 ≤ r := hL'.le.trans hr
  have hsR : (s : ℝ) * L ≤ h * r :=
    (le_div_iff₀ hL').mp (Nat.floor_le (by positivity))
  have hsle : (s : ℝ) * L ≤ r := hsR.trans (mul_le_of_le_one_left hr' hh')
  have hlo : (s : ℝ) * L < (o.1 : ℝ) * L := by linarith only [hL', hr, hsle, ha]
  have hup : ((o.1 + s : ℕ) : ℝ) * L ≤ (m : ℝ) * L := by
    push_cast
    linarith only [hr', hsle, hb]
  have hso : s < o.1 := by exact_mod_cast (lt_of_mul_lt_mul_right hlo hL'.le)
  have hsm : o.1 + s ≤ m := by exact_mod_cast (le_of_mul_le_mul_right hup hL')
  change 1 ≤ o.1 - s ∧ o.1 - s < o.1 ∧ o.1 < o.1 + s ∧ o.1 + s ≤ m
  change 1 ≤ s at hs
  omega

/-- The window in the coordinates of sample `e` is the translated reference window. -/
theorem splice_window_mem_pair (t r h b W : ℝ) (L d : ℕ) (o ō : Site) (e : Bool) (σ y : ℤ) :
    y ∈ windowHeights t L d (pairSite o ō e) r h b W σ ↔
      y ∈ (· + if e then (ō.2 - o.2) * d else 0) '' windowHeights t L d o r h b W σ := by
  cases e
  · simp only [pairSite, Bool.false_eq_true, ite_false, add_zero, image_id']
  · change y ∈ windowHeights t L d ō r h b W σ ↔
      ∃ x ∈ windowHeights t L d o r h b W σ, x + (ō.2 - o.2) * d = y
    constructor
    · intro hy
      let x := y - (ō.2 - o.2) * d
      have hx : x + (ō.2 - o.2) * d = y := sub_add_cancel _ _
      exact ⟨x, (splice_window_translate t r h b W L d o ō σ x).mpr (hx ▸ hy), hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact (splice_window_translate t r h b W L d o ō σ x).mp hx

/-- The transverse midpoint bound is invariant under the alignment of the two sites. -/
theorem splice_edge_region_pair (t B : ℝ) (L d : ℕ) (o ō : Site) (e : Bool) (x : Edge 1) :
    |relHeight t (siteVertex L d (pairSite o ō e)) (edgeMidpoint x)| < B ↔
      x ∈ (if e then edgeShift (siteShift L d o ō) else Equiv.refl _) ''
        {x | |relHeight t (siteVertex L d o) (edgeMidpoint x)| < B} := by
  cases e
  · simp only [pairSite, Bool.false_eq_true, ite_false, Equiv.coe_refl, image_id, mem_ofPred_eq]
  · obtain ⟨y, rfl⟩ := (edgeShift (siteShift L d o ō)).surjective x
    have hh : relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) y)) =
        relHeight t (siteVertex L d o) (edgeMidpoint y) := by
      rw [upper_shift_midpoint]
      simp only [relHeight, siteShift, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast]
      ring
    simp only [pairSite, ite_true, hh]
    constructor
    · exact fun hy => ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, he⟩
      exact (edgeShift (siteShift L d o ō)).injective he ▸ hz

end FPPCurvature
