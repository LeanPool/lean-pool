/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith

/-! The coordinates at the two outside endpoints of the frame decomposition. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem outside_channelHeight_eq (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site)
    (i : Fin 4) (v : Vertex 1) :
    channelHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) v + rowShift μ t L d r o i =
      scaledY μ t (siteVertex L d o) r v := by
  simp only [channelHeight, rowShift, scaledY, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub, sub_zero, ← add_div]
  congr 1
  ring

private theorem outside_channelTime_eq (L d : ℕ) (r : ℝ) (o : Site) (i : Fin 4) (v : Vertex 1) :
    channelTime L r (rowCut L r o i) v +
      (((rowCut L r o i - o.1 : ℤ) : ℝ) * L) / r =
      scaledU (siteVertex L d o) r v := by
  simp only [channelTime, scaledU, siteVertex, cutSite, vtx, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, ← add_div]
  congr 1
  ring

private theorem outside_segment_columns {L : ℕ} (hL : 1 ≤ L) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a b : ℕ} (hab : a < b) (hb : b ≤ p.length)
    {c : ℤ} {ℓ : ℕ} (h : IsLayeredWalk L c (c + ℓ) ((p.drop a).take (b - a))) :
    c * L ≤ (p.getVert a).1 ∧ (p.getVert b).1 ≤ (c + ℓ) * L := by
  let q := (p.drop a).take (b - a)
  have hn : ¬q.Nil := by
    rw [← Walk.length_eq_zero_iff]
    dsimp only [q]
    rw [← Walk.length_darts, Walk.darts_take, Walk.darts_drop, List.length_take,
      List.length_drop, Walk.length_darts]
    omega
  have hc := compact_walk_columns hL q h hn
  have hstart := hc _ q.start_mem_support
  have hend := hc _ q.end_mem_support
  refine ⟨hstart.1, ?_⟩
  have hend' := hend.2
  change ((p.drop a).getVert (b - a)).1 ≤ _ at hend'
  simpa only [Walk.drop_getVert, Nat.add_sub_of_le hab.le] using hend'

/-- The first outside endpoint is at scaled time `-2 + O(εv)` and close to its row's initial
witness height. -/
theorem outside_first_endpoint (μ : PtNorm 1) (t : ℝ) {L d n : ℕ}
    (hL : 1 ≤ L) (hn : 0 < n) (o : Site) {Si Hs εv Y H : ℝ} (hH : |Y| ≤ H)
    (J : Cls) (box : Set (Vertex 1)) (ω : Config 1) (bc : ℝ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (a b : ℕ) :
    let r : ℝ := 2 * (n : ℝ) * L
    RowSegment μ t r 1 L (rowCut L r o 0) (rowLayers L r 0) (rowBase t L d r o 0)
      Si Hs εv (fun s => lerp Y (sideHeight J) s - rowShift μ t L d r o 0) bc box ω p a b →
    -2 ≤ scaledU (siteVertex L d o) r (p.getVert a) ∧
    scaledU (siteVertex L d o) r (p.getVert a) ≤ -2 + εv ∧
    |scaledY μ t (siteVertex L d o) r (p.getVert a) - Y| ≤ (H + 2) * εv := by
  dsimp only
  intro hp
  let r : ℝ := 2 * (n : ℝ) * L
  let c := rowCut L r o 0
  let s := channelTime L r c (p.getVert a)
  have hL₀ : 0 < L := hL
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨hab, hb, hlayered, _, _, _, _, _, _, ht, _, hy, _⟩ := hp
  have hs₀ : 0 ≤ s := by
    unfold s channelTime
    refine div_nonneg ?_ hr.le
    have hh : c * L ≤ (p.getVert a).1 := (outside_segment_columns hL p hab hb hlayered).1
    exact_mod_cast (sub_nonneg.mpr hh)
  have hs₁ : s ≤ εv := ht
  have hshift : (((c - o.1 : ℤ) : ℝ) * L) / r = -2 := by
    dsimp only [c, r]
    rw [(outside_row_geometry hL₀ o n 0).1]
    simp
    field_simp
    ring
  have hu := outside_channelTime_eq L d r o 0 (p.getVert a)
  change s + (((c - o.1 : ℤ) : ℝ) * L) / r = _ at hu
  rw [hshift] at hu
  refine ⟨by linarith only [hu, hs₀], by linarith only [hu, hs₁], ?_⟩
  have hy' := hy a le_rfl hab.le
  have heq := outside_channelHeight_eq μ t r L d o 0 (p.getVert a)
  have hclose : |scaledY μ t (siteVertex L d o) r (p.getVert a) -
      lerp Y (sideHeight J) s| ≤ εv := by
    rw [← heq]
    convert hy' using 2
    exact (by ring)
  have hside : |sideHeight J| ≤ 1 := by cases J <;> norm_num [sideHeight]
  have hlerp : |lerp Y (sideHeight J) s - Y| ≤ (H + 1) * εv := by
    rw [lerp, add_sub_cancel_left, abs_mul, abs_of_nonneg hs₀, mul_comm s]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add hside hH) |>.trans_eq (add_comm _ _))
      hs₁ hs₀ (by linarith only [hH, abs_nonneg Y])
  calc
    _ ≤ _ := abs_sub_le _ (lerp Y (sideHeight J) s) _
    _ ≤ εv + (H + 1) * εv := add_le_add hclose hlerp
    _ = _ := by ring

/-- The last outside endpoint is at scaled time `2 - O(εv)` and close to its row's final
witness height. -/
theorem outside_last_endpoint (μ : PtNorm 1) (t : ℝ) {L d n : ℕ}
    (hL : 1 ≤ L) (hn : 0 < n) (o : Site) {Si Hs εv Y H : ℝ} (hH : |Y| ≤ H)
    (box : Set (Vertex 1)) (ω : Config 1) (bc : ℝ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (a b : ℕ) :
    let r : ℝ := 2 * (n : ℝ) * L
    RowSegment μ t r 1 L (rowCut L r o 3) (rowLayers L r 3) (rowBase t L d r o 3)
      Si Hs εv (fun s => lerp 0 Y s - rowShift μ t L d r o 3) bc box ω p a b →
    2 - εv ≤ scaledU (siteVertex L d o) r (p.getVert b) ∧
    scaledU (siteVertex L d o) r (p.getVert b) ≤ 2 ∧
    |scaledY μ t (siteVertex L d o) r (p.getVert b) - Y| ≤ (H + 2) * εv := by
  dsimp only
  intro hp
  let r : ℝ := 2 * (n : ℝ) * L
  let c := rowCut L r o 3
  let s := channelTime L r c (p.getVert b)
  have hL₀ : 0 < L := hL
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨hab, hb, hlayered, _, _, _, _, _, _, _, ht, hy, _⟩ := hp
  have hs₁ : s ≤ 1 := by
    have hh := (outside_segment_columns hL p hab hb hlayered).2
    change (p.getVert b).1 ≤ (c + rowLayers L r 3) * L at hh
    rw [add_mul] at hh
    have hbound : (((p.getVert b).1 - c * L : ℤ) : ℝ) ≤
        (((rowLayers L r 3 : ℤ) * L : ℤ) : ℝ) := by
      exact_mod_cast (show (p.getVert b).1 - c * L ≤ (rowLayers L r 3 : ℤ) * L by omega)
    rw [show rowLayers L r 3 = 2 * n by simpa [r] using (outside_row_geometry hL₀ o n 3).2]
      at hbound
    unfold s channelTime
    apply (div_le_one₀ hr).2
    push_cast at hbound
    simpa [r] using hbound
  have hs₀ : 1 - εv ≤ s := ht
  have hshift : (((c - o.1 : ℤ) : ℝ) * L) / r = 1 := by
    dsimp only [c, r]
    rw [(outside_row_geometry hL₀ o n 3).1]
    simp only [Int.reduceNeg, Fin.isValue, Matrix.cons_val, add_sub_cancel_left, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, div_self_eq_one₀, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
      Nat.cast_eq_zero, false_or, not_or]
    exact ⟨hn.ne', hL₀.ne'⟩
  have hu := outside_channelTime_eq L d r o 3 (p.getVert b)
  change s + (((c - o.1 : ℤ) : ℝ) * L) / r = _ at hu
  rw [hshift] at hu
  refine ⟨by linarith only [hu, hs₀], by linarith only [hu, hs₁], ?_⟩
  have hy' := hy b hab.le le_rfl
  have heq := outside_channelHeight_eq μ t r L d o 3 (p.getVert b)
  have hclose : |scaledY μ t (siteVertex L d o) r (p.getVert b) - lerp 0 Y s| ≤ εv := by
    rw [← heq]
    convert hy' using 2
    exact (by ring)
  have hlerp : |lerp 0 Y s - Y| ≤ (H + 1) * εv := by
    rw [show lerp 0 Y s - Y = -(1 - s) * Y by unfold lerp; ring,
      abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs₁)]
    rw [mul_comm (1 - s)]
    exact mul_le_mul (by linarith only [hH]) (by linarith only [hs₀]) (by linarith only [hs₁])
      (by linarith only [hH, abs_nonneg Y])
  calc
    _ ≤ _ := abs_sub_le _ (lerp 0 Y s) _
    _ ≤ εv + (H + 1) * εv := add_le_add hclose hlerp
    _ = _ := by ring

/-- Rounding the height on a cut changes the scaled transverse position by at most half a
lattice spacing. -/
theorem outside_round_height (μ : PtNorm 1) (t r : ℝ) {L : ℕ} (o v : Vertex 1) (c : ℤ)
    (hW : 0 < scaleW μ r t) :
    let y := round ((v.2 0 : ℝ) + t * (((c * L : ℤ) : ℝ) - v.1))
    |scaledY μ t o r (cutSite L c y) - scaledY μ t o r v| ≤ (1 / 2) / scaleW μ r t := by
  dsimp only
  rw [scaledY, scaledY, ← sub_div, abs_div, abs_of_pos hW]
  apply div_le_div_of_nonneg_right _ hW.le
  let x := (v.2 0 : ℝ) + t * (((c * L : ℤ) : ℝ) - v.1)
  have he : lineOffset t 0 (cutSite L c (round x) - o) - lineOffset t 0 (v - o) =
      (round x : ℝ) - x := by
    simp only [x, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, sub_zero,
      cutSite, vtx]
    ring
  rw [he, abs_sub_comm]
  exact abs_sub_round x

end FPPCurvature
