/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Splice

/-! Exact band and hole-face data for the final restored walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem restore_observable_layer_shift {L d : ℕ} (hL : 1 ≤ L) (o o' : Site) (x : Edge 1) :
    layerOf L (edgeShift (siteShift L d o o') x) = layerOf L x + ((o'.1 : ℤ) - o.1) := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    let k : ℤ := (o'.1 : ℤ) - o.1
    let s : ℤ := k * L
    change min (u.1 + s) (v.1 + s) / L = min u.1 v.1 / L + k
    rw [show min (u.1 + s) (v.1 + s) = min u.1 v.1 + s by omega]
    exact Int.add_mul_ediv_right _ _ (by omega)

/-- The retained band edge data is invariant under the shift to the original sample. -/
theorem restore_band_membership_of_shift {L d m m' : ℕ} (hL : 1 ≤ L)
    (r h : ℝ) (hr : 0 ≤ r) (hh : h < 1 / 16) (o o' : Site)
    {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (R : FullWalk L m')
    {yb yn yd yu n : ℤ} (hcut : scaledCut L r o (-h) = n)
    (left : (latticeGraph 1).Walk (cutSite L (scaledCut L r o (-7 / 16)) yb)
      (cutSite L (n) yn))
    (right : (latticeGraph 1).Walk (cutSite L (scaledCut L r o (1 / 8)) yd)
      (cutSite L (scaledCut L r o (7 / 16)) yu))
    (hn : n ≤ (o.1 : ℤ))
    (hp : (o.1 : ℤ) + 1 ≤ scaledCut L r o (1 / 8)) :
    let k : ℤ := (o'.1 : ℤ) - o.1
    let w : ℤ := (o'.2 - o.2) * d
    (∀ x, scaledCut L r o (-7 / 16) ≤ layerOf L x → layerOf L x < n →
      (x ∈ walkEdgeSet W.pre ↔ x ∈ walkEdgeSet left)) →
    (∀ x, scaledCut L r o (1 / 8) ≤ layerOf L x → layerOf L x < scaledCut L r o (7 / 16) →
      (x ∈ walkEdgeSet W.post ↔ x ∈ walkEdgeSet right)) →
    (∀ x, scaledCut L r o (-7 / 16) + k ≤ layerOf L x → layerOf L x < n + k →
      (x ∈ walkEdgeSet R.walk ↔ x ∈ walkEdgeSet (restoreShiftWalk k w left))) →
    (∀ x, scaledCut L r o (1 / 8) + k ≤ layerOf L x → layerOf L x < scaledCut L r o (7 / 16) + k →
      (x ∈ walkEdgeSet R.walk ↔ x ∈ walkEdgeSet (restoreShiftWalk k w right))) →
    ∀ x : Edge 1, InBands L r o x →
      (x ∈ walkEdgeSet W.pre ∨ x ∈ walkEdgeSet W.post ↔
        edgeShift (siteShift L d o o') x ∈ walkEdgeSet R.walk) := by
  intro k w hl hr' hl' hr'' x hx
  let x' := edgeShift (siteShift L d o o') x
  have hs : layerOf L x' = layerOf L x + k := restore_observable_layer_shift hL o o' x
  have hb := restore_band_layer_brackets o hr hh hx
  rw [hcut] at hb
  rcases hb with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hnot := restore_not_mem_walkEdgeSet_of_layer W.post_layered
      (Or.inl (hhi.trans_le (hn.trans (by omega))) :
        layerOf L x < (o.1 : ℤ) + 1 ∨ (m : ℤ) ≤ layerOf L x)
    refine (or_iff_left hnot).trans ((hl x hlo hhi).trans ?_)
    exact (restore_mem_shiftWalk k w left x).symm.trans
      (hl' x' (by rw [hs]; exact add_le_add_left hlo _)
        (by rw [hs]; exact add_lt_add_left hhi _)).symm
  · have hnot := restore_not_mem_walkEdgeSet_of_layer W.pre_layered
      (Or.inr (show (o.1 : ℤ) ≤ layerOf L x by omega) :
        layerOf L x < 0 ∨ (o.1 : ℤ) ≤ layerOf L x)
    refine (or_iff_right hnot).trans ((hr' x hlo hhi).trans ?_)
    exact (restore_mem_shiftWalk k w right x).symm.trans
      (hr'' x' (by rw [hs]; exact add_le_add_left hlo _)
        (by rw [hs]; exact add_lt_add_left hhi _)).symm

/-- Identify the two option heights with those of the ordinary walks on the exterior sides. -/
theorem restore_option_face_heights {L d m : ℕ} {o : Site}
    {κ : OptionKind} (W : OptionWalk L d m o.1 κ) {s : ℕ} (hs : 0 < s) (hso : s ≤ o.1) :
    W.cutHeight (o.1 - s) = walkCutHeight L ((o.1 : ℤ) - s) W.pre ∧
    W.cutHeight ((o.1 : ℤ) + s).toNat = walkCutHeight L ((o.1 : ℤ) + s) W.post := by
  constructor
  · rw [OptionWalk.cutHeight, ite_eq_left (Nat.sub_le ..), Nat.cast_sub hso]
  · have hc : ((o.1 : ℤ) + s).toNat = o.1 + s := by omega
    rw [hc, OptionWalk.cutHeight, ite_eq_right (by omega), Nat.cast_add]

end FPPCurvature
