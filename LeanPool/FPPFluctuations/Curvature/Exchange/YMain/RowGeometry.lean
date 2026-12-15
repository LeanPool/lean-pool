/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Row geometry for the four-interval exchange change. -/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At the marked radii the number of layers matches the scaled channel length exactly. -/
theorem yMain_row_length {L : ℕ} (hL : 0 < L) (s : ℕ) (i : Fin 4) :
    (rowLayers L (2 * s * L) i : ℝ) * L = rowLength i * (2 * s * L) := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have h (n : ℕ) (hn : rowLength i * (2 * (s : ℝ) * L) = (n : ℝ) * L) :
      (rowLayers L (2 * s * L) i : ℝ) * L = rowLength i * (2 * s * L) := by
    rw [upper_rowLayers_eq _ _ _ hL' hn, hn]
  fin_cases i
  · exact h (2 * s) (by norm_num [rowLength])
  · exact h s (by norm_num [rowLength]; ring)
  · exact h s (by norm_num [rowLength]; ring)
  · exact h (2 * s) (by norm_num [rowLength])

private theorem yMain_row_cut_time {L : ℕ} (hL : 0 < L) (s : ℕ) (o : Site) (i : Fin 4) :
    (rowCut L (2 * s * L) o i : ℝ) * L = (o.1 : ℝ) * L + rowStart i * (2 * s * L) := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have h (n : ℤ) (hn : rowStart i * (2 * (s : ℝ) * L) = (n : ℝ) * L) :
      (rowCut L (2 * s * L) o i : ℝ) * L = (o.1 : ℝ) * L + rowStart i * (2 * s * L) := by
    rw [rowCut, upper_scaledCut_eq _ _ _ _ hL' hn, hn, Int.cast_add, Int.cast_natCast, add_mul]
  fin_cases i
  · exact h (-4 * (s : ℤ)) (by norm_num [rowStart]; ring)
  · exact h (-2 * (s : ℤ)) (by norm_num [rowStart])
  · exact h s (by norm_num [rowStart]; ring)
  · exact h (2 * (s : ℤ)) (by norm_num [rowStart])

/-- Non-joining row edges have midpoint strictly between the row's start and end. -/
theorem yMain_midpoint_in_row {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site) (i : Fin 4)
    {x : Edge 1}
    (hx : x ∈ layerBand L (rowCut L (2 * s * L) o i)
      (rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i)) :
    let r : ℝ := 2 * s * L
    let time := (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)
    rowStart i * r < time ∧ time < (rowStart i + rowLength i) * r := by
  dsimp only
  obtain ⟨hn, hlo, hhi⟩ := hx
  obtain ⟨hleft, hright⟩ :=
    upper_layer_midpoint_strict (by omega) (layerOf L x) x ⟨hn, rfl⟩
  have hL' : (0 : ℝ) ≤ L := by positivity
  have hlo' := mul_le_mul_of_nonneg_right
    (show (rowCut L (2 * s * L) o i : ℝ) ≤ (layerOf L x : ℝ) by exact_mod_cast hlo) hL'
  have hhiInt : layerOf L x + 1 ≤ rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i := by
    omega
  have hhi' := mul_le_mul_of_nonneg_right
    (show ((layerOf L x + 1 : ℤ) : ℝ) ≤
      ((rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i : ℤ) : ℝ) by
        exact_mod_cast hhiInt) hL'
  rw [Int.cast_mul, Int.cast_natCast] at hleft hright
  rw [yMain_row_cut_time hL s o i] at hlo'
  push_cast at hhi' hright
  rw [add_mul (↑(rowCut L (2 * s * L) o i) : ℝ), yMain_row_cut_time hL s o i, yMain_row_length hL s
    i] at hhi'
  simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
  rw [add_mul]
  exact ⟨by linarith only [hlo', hleft], by linarith only [hhi', hright]⟩

/-- The midpoint of a row edge belongs to the annulus on which the channel tests read. -/
theorem yMain_row_annulus {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site) (i : Fin 4)
    {x : Edge 1}
    (hx : x ∈ layerBand L (rowCut L (2 * s * L) o i)
      (rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i)) :
    let r : ℝ := 2 * s * L
    let time := (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)
    1 / 2 * r ≤ |time| ∧ |time| ≤ 2 * r := by
  let r : ℝ := 2 * s * L
  let time := (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)
  obtain ⟨hlo, hhi⟩ := yMain_midpoint_in_row hL s d o i hx
  change rowStart i * r < time at hlo
  change time < (rowStart i + rowLength i) * r at hhi
  change 1 / 2 * r ≤ |time| ∧ |time| ≤ 2 * r
  have hr : 0 ≤ r := by positivity
  fin_cases i <;> norm_num [rowStart, rowLength] at hlo hhi
  · rw [abs_of_nonpos (by linarith only [hhi, hr] : time ≤ 0)]
    constructor <;> linarith only [hlo, hhi, hr]
  · rw [abs_of_nonpos (by linarith only [hhi, hr] : time ≤ 0)]
    constructor <;> linarith only [hlo, hhi, hr]
  · rw [abs_of_nonneg (by linarith only [hlo, hr] : 0 ≤ time)]
    constructor <;> linarith only [hlo, hhi, hr]
  · rw [abs_of_nonneg (by linarith only [hlo, hr] : 0 ≤ time)]
    constructor <;> linarith only [hlo, hhi, hr]

/-- The absolute transverse offset of a rounded row base is at most half a lattice unit. -/
theorem yMain_rowShift_mul (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (i : Fin 4)
    (hW : 0 < scaleW μ r t) : |rowShift μ t L d r o i| * scaleW μ r t ≤ 1 / 2 := by
  let v : ℝ := t * (((rowCut L r o i - o.1 : ℤ) : ℝ) * L)
  have he : lineOffset t 0
      (cutSite L (rowCut L r o i) (rowBase t L d r o i) - siteVertex L d o) =
      (round v : ℝ) - v := by
    simp only [v, rowBase, lineOffset, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub,
      Pi.sub_apply, add_sub_cancel_left, sub_zero, ← sub_mul, Int.cast_mul, Int.cast_natCast]
  rw [rowShift, abs_div, abs_of_pos hW, div_mul_cancel₀ _ hW.ne', he, abs_sub_comm]
  exact abs_sub_round v

/-- The global midpoint height differs from the channel midpoint height by the row rounding. -/
theorem yMain_midpoint_height_eq (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (i : Fin 4)
    (x : Edge 1) (hW : scaleW μ r t ≠ 0) :
    relHeight t (siteVertex L d o) (edgeMidpoint x) =
      (channelMidHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) x +
        rowShift μ t L d r o i) * scaleW μ r t := by
  rw [channelMidHeight, rowShift, add_mul, div_mul_cancel₀ _ hW, div_mul_cancel₀ _ hW]
  simp only [relHeight, lineOffset, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply,
    sub_zero, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

/-- Channel support lies within the global height cutoff required in the matching frame. -/
theorem yMain_channel_height_lt (μ : PtNorm 1) (t r Dc D : ℝ) (L d : ℕ) (o : Site) (i : Fin 4)
    (hW : 1 ≤ scaleW μ r t) (hD : Dc + 3 ≤ D)
    {x : Edge 1} (hx : x ∈ channelRegion μ t r L (rowCut L r o i) (rowLayers L r i)
      (rowBase t L d r o i) Dc) :
    |relHeight t (siteVertex L d o) (edgeMidpoint x)| < (D - 1) * scaleW μ r t := by
  have hw : 0 < scaleW μ r t := zero_lt_one.trans_le hW
  rw [yMain_midpoint_height_eq μ t r L d o i x hw.ne', abs_mul, abs_of_pos hw]
  calc
    _ ≤ (|channelMidHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) x| +
          |rowShift μ t L d r o i|) * scaleW μ r t :=
      mul_le_mul_of_nonneg_right (abs_add_le ..) hw.le
    _ ≤ (Dc + 1) * scaleW μ r t + 1 / 2 := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hx.2 hw.le) (yMain_rowShift_mul μ t r L d o i hw)
    _ < (Dc + 2) * scaleW μ r t := by
      rw [add_mul, add_mul, one_mul, two_mul]
      linarith only [hW]
    _ ≤ (D - 1) * scaleW μ r t := mul_le_mul_of_nonneg_right (by linarith only [hD]) hw.le

/-- Channel support lies in the prescribed primary change region about the same site. -/
theorem yMain_channel_subset_change (μ : PtNorm 1) (t Dc D : ℝ) (L s d : ℕ) (o : Site)
    (i : Fin 4) (hL : 0 < L) (hW : 1 ≤ scaleW μ (2 * s * L) t) (hD : Dc + 3 ≤ D)
    {x : Edge 1} (hx : x ∈ channelRegion μ t (2 * s * L) L (rowCut L (2 * s * L) o i)
      (rowLayers L (2 * s * L) i) (rowBase t L d (2 * s * L) o i) Dc) :
    (WeightKind.primary, x) ∈ changeRegion t (2 * s * L) (scaleW μ (2 * s * L) t) D
      (siteVertex L d o) := by
  let r : ℝ := 2 * s * L
  let time := (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)
  obtain ⟨hl, hh⟩ := yMain_midpoint_in_row hL s d o i hx.1
  change rowStart i * r < time at hl
  change time < (rowStart i + rowLength i) * r at hh
  have hy := yMain_channel_height_lt μ t r Dc D L d o i hW hD hx
  have hs : (WeightKind.primary, x) ∈
      primarySlab t r (scaleW μ r t) (rowStart i) (rowStart i + rowLength i) (D - 1)
        (siteVertex L d o) := ⟨rfl, hl.le, hh.le, hy⟩
  fin_cases i <;> norm_num [rowStart, rowLength] at hs
  · exact Or.inl (Or.inl (Or.inl hs))
  · exact Or.inl (Or.inl (Or.inr (by simpa only [neg_div] using hs)))
  · exact Or.inl (Or.inr hs)
  · exact Or.inr hs

/-- Translating the site shifts the initial row cut by the difference of the site cuts. -/
theorem yMain_rowCut_site_shift (L : ℕ) (r : ℝ) (o ō : Site) (i : Fin 4) :
    rowCut L r ō i = rowCut L r o i + ((ō.1 : ℤ) - o.1) := by
  simp only [rowCut, scaledCut]
  omega

/-- Translating the site adds its integer height difference to the rounded row-base height. -/
theorem yMain_rowBase_site_shift (t r : ℝ) (L d : ℕ) (o ō : Site) (i : Fin 4) :
    rowBase t L d r ō i = rowBase t L d r o i + (ō.2 - o.2) * d := by
  have hc : rowCut L r ō i - (ō.1 : ℤ) = rowCut L r o i - (o.1 : ℤ) := by
    rw [yMain_rowCut_site_shift L r o ō i]
    omega
  rw [rowBase, rowBase, hc, sub_mul]
  omega

/-- The rounding offset in scaled height is intrinsic to the row and its slope. -/
theorem yMain_rowShift_site_shift (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o ō : Site) (i : Fin 4) :
    rowShift μ t L d r ō i = rowShift μ t L d r o i := by
  rw [rowShift, rowShift, yMain_rowBase_site_shift t r L d o ō i,
    yMain_rowCut_site_shift L r o ō i]
  congr 1
  simp only [lineOffset, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    sub_zero, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add]
  ring

/-- Translating the edge and the site together preserves both components of its midpoint offset. -/
theorem yMain_site_midpoint_shift (L d : ℕ) (o ō : Site) (t : ℝ) (x : Edge 1) :
    (edgeMidpoint (edgeShift (siteShift L d o ō) x)).1 - ((siteVertex L d ō).1 : ℝ) =
      (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ) ∧
    relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) x)) =
      relHeight t (siteVertex L d o) (edgeMidpoint x) := by
  have hx : (edgeMidpoint (edgeShift (siteShift L d o ō) x)).1 - ((siteVertex L d ō).1 : ℝ) =
      (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ) := by
    rw [upper_shift_midpoint]
    simp only [siteShift, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  refine ⟨hx, ?_⟩
  rw [relHeight, relHeight, hx]
  congr 1
  rw [upper_shift_midpoint]
  simp only [siteShift, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  ring

/-- The middle two rows exchange their primary field inside the swap rectangle. -/
def yMainInner (i : Fin 4) : Bool := decide (i = 1 ∨ i = 2)

/-- The time cutoff of the swap lies exactly between adjacent rows. -/
theorem yMain_row_swap_time {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site) (i : Fin 4)
    {x : Edge 1}
    (hx : x ∈ layerBand L (rowCut L (2 * s * L) o i)
      (rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i)) :
    let r : ℝ := 2 * s * L
    let time := (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)
    |time| ≤ r ↔ yMainInner i = true := by
  let r : ℝ := 2 * s * L
  let time := (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)
  obtain ⟨hl, hh⟩ := yMain_midpoint_in_row hL s d o i hx
  change rowStart i * r < time at hl
  change time < (rowStart i + rowLength i) * r at hh
  change |time| ≤ r ↔ _
  have hr : 0 ≤ r := by positivity
  fin_cases i <;> norm_num [rowStart, rowLength] at hl hh
  · have hh' : ¬ |time| ≤ r := fun hp => by linarith only [hh, (abs_le.mp hp).1]
    exact iff_of_false hh' (by decide)
  · have hh' : |time| ≤ r := abs_le.mpr ⟨by linarith only [hl], by linarith only [hh, hr]⟩
    exact iff_of_true hh' (by decide)
  · have hh' : |time| ≤ r := abs_le.mpr ⟨by linarith only [hl, hr], by linarith only [hh]⟩
    exact iff_of_true hh' (by decide)
  · have hh' : ¬ |time| ≤ r := fun hp => by linarith only [hl, (abs_le.mp hp).2]
    exact iff_of_false hh' (by decide)

/-- Every row edge is exterior to a strictly smaller central refill. -/
theorem yMain_row_not_in_hole {L : ℕ} (hL : 0 < L) {s : ℕ} (hs : 0 < s) (d : ℕ) (o : Site)
    (t W h D : ℝ) (hh : h < 1 / 2) (i : Fin 4) {x : Edge 1}
    (hx : x ∈ layerBand L (rowCut L (2 * s * L) o i)
      (rowCut L (2 * s * L) o i + rowLayers L (2 * s * L) i)) :
    (WeightKind.primary, x) ∉ scaledBox t (2 * s * L) W h D (siteVertex L d o) := by
  intro hc
  have hr : 0 < (2 : ℝ) * s * L := by positivity
  exact (not_lt_of_ge ((yMain_row_annulus hL s d o i hx).1.trans hc.1))
    (mul_lt_mul_of_pos_right hh hr)

/-- On a changeable edge the swap reads the inner sample precisely for the middle rows. -/
theorem yMain_channel_mem_swap {L : ℕ} (hL : 0 < L) (s d : ℕ) (o : Site)
    (μ : PtNorm 1) (t Dc D : ℝ) (i : Fin 4) (hW : 1 ≤ scaleW μ (2 * s * L) t) (hD : Dc + 3 ≤ D)
    {x : Edge 1} (hx : x ∈ channelRegion μ t (2 * s * L) L (rowCut L (2 * s * L) o i)
      (rowLayers L (2 * s * L) i) (rowBase t L d (2 * s * L) o i) Dc) :
    (WeightKind.primary, x) ∈ scaledBox t (2 * s * L) (scaleW μ (2 * s * L) t) 1 D
      (siteVertex L d o) ↔ yMainInner i = true := by
  have hy := yMain_channel_height_lt μ t (2 * s * L) Dc D L d o i hW hD hx
  have hy' : |relHeight t (siteVertex L d o) (edgeMidpoint x)| ≤ D * scaleW μ (2 * s * L) t :=
    hy.le.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (zero_le_one.trans hW))
  have ht := yMain_row_swap_time hL s d o i hx.1
  constructor
  · intro hm
    exact ht.mp (by simpa only [one_mul] using hm.1)
  · intro hm
    exact ⟨by simpa only [one_mul] using ht.mpr hm, hy'⟩

end FPPCurvature
