/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CorePieces
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutGeometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutTimes
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameEndpoints
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameFaces
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameGaps
import Mathlib.Tactic.Linarith

/-! The exact old core partition determined by the two trim and correction intervals
and the two faces of the dyadic hole. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- The box-free incoming core splits at the half-radius anchor, the end of the left
correction, and the near face. The row estimate controls the trim's first vertex. -/
theorem restore_frame_partition_incoming {L d m : ℕ} (hL : 1 ≤ L) {o : Site}
    {r h : ℝ} (hr : 0 < r) (hh : h < 1 / 16) {s s₁₆ : ℕ} (hs : 0 < s)
    (hrs : r = 2 * s * L) (hr₁₆ : r = 16 * s₁₆ * L)
    {σ : ℤ} (hσ : 1 ≤ σ) (hσr : h * r = (σ : ℝ) * L)
    (μ : PtNorm 1) (t : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (l : Fin 2)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hbox : ∀ i, edgesWithin L (box i) ⊆
      layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i))
    (hrows : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (K : ℝ) (hK : 1 ≤ K) (hy₁ : |y₁ (clsOf l)| ≤ K) (hy₂ : |y₂ (clsOf l)| ≤ K)
    (hy₃ : |y₃| ≤ K) (hy₄ : |y₄| ≤ K) :
    let U := scaledU (siteVertex L d o) r
    let Y := scaledY μ t (siteVertex L d o) r
    let a := scaledCut L r o (-1 / 2)
    let b := scaledCut L r o (-7 / 16)
    let n := (o.1 : ℤ) - σ
    let i := (o.1 : ℤ) - 2 * s
    IsLayeredWalk L i o.1 (W.pre.drop b₁) ∧ (∀ j, ¬ VisitsBox L (box j) (W.pre.drop b₁)) ∧
    b₁ ≤ W.pre.length ∧
    (-1 / 2 - εv ≤ U (W.pre.getVert b₁) ∧ U (W.pre.getVert b₁) ≤ -1 / 2) ∧
    |Y (W.pre.getVert b₁) - y₂ (clsOf l)| ≤ εv + (2 * K) * (2 * εv) ∧
    a ≤ b ∧ b ≤ n ∧ n ≤ o.1 ∧
    ∃ (ya yb yn : ℤ)
      (trim : (latticeGraph 1).Walk (W.pre.getVert b₁) (cutSite L a ya))
      (first : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
      (keep : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L n yn))
      (hole : (latticeGraph 1).Walk (cutSite L n yn) (cutSite L o.1 W.y₁)),
      W.pre.drop b₁ = trim.append (first.append (keep.append hole)) ∧
      IsLayeredWalk L i a trim ∧ IsLayeredWalk L a b first ∧
      IsLayeredWalk L b n keep ∧ IsLayeredWalk L n o.1 hole ∧
      (∀ x, b ≤ layerOf L x → layerOf L x < n →
        (x ∈ walkEdgeSet W.pre ↔ x ∈ walkEdgeSet keep)) ∧ walkCutHeight L n W.pre = yn := by
  intro U Y a b n i
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have ha (y : ℤ) : U (cutSite L a y) = -1 / 2 := by
    simpa only [show ((-8 : ℤ) : ℝ) / 16 = -1 / 2 by norm_num] using
      restore_time_grid_cut (d := d) hL₀ o hr hr₁₆ (-8) y
  have hb (y : ℤ) : U (cutSite L b y) = -7 / 16 := by
    simpa only [show ((-7 : ℤ) : ℝ) / 16 = -7 / 16 by norm_num] using
      restore_time_grid_cut (d := d) hL₀ o hr hr₁₆ (-7) y
  have hn (y : ℤ) : U (cutSite L n y) = -h := (restore_time_hole_faces (d := d) o hr hσr y).1
  obtain ⟨_, _, _, _, hc, hnc, _, _⟩ :=
    restore_frame_box_free hL hs hrs μ t S Hs εv box _ _ _ _ _ _ _ _
      ω W l hbox hrows
  obtain ⟨_, _, _, _, ht, _, hy, _, _, _, _, _⟩ :=
    restore_frame_endpoint_control hL hs hrs μ t S Hs εv box _ _ _ _ _ _ _ _
      ω W l hrows K hK hy₁ hy₂ hy₃ hy₄
  have hpre := (restore_frame_outer_core_faces hL hrs μ t S Hs εv box _ _ _ _ _ _ _ _
    ω W l hrows).1
  have hab : a ≤ b := (restore_cut_le_iff_time hL hr (siteVertex L d o) a b 0 0).mp
    (by change U (cutSite L a 0) ≤ U (cutSite L b 0); rw [ha, hb]; norm_num)
  have hbn : b ≤ n := (restore_cut_le_iff_time hL hr (siteVertex L d o) b n 0 0).mp
    (by change U (cutSite L b 0) ≤ U (cutSite L n 0); rw [hb, hn]; linarith only [hh])
  have hni : n ≤ o.1 := by dsimp [n]; omega
  have hcol : (W.pre.getVert b₁).1 ≤ a * L :=
    (restore_scaledU_le_iff (siteVertex L d o) (W.pre.getVert b₁) (cutSite L a 0) hr).mp
      (by change U (W.pre.getVert b₁) ≤ U (cutSite L a 0); rw [ha]; exact ht.2)
  exact ⟨hc, hnc, hrows.2.2.2.1.2.1, ht, hy, hab, hbn, hni,
    restore_incoming_core_pieces hL W.pre b₁ hpre hc hcol hab hbn hni⟩

/-- The box-free outgoing core splits at the far face, the adjustment's end, the start of
the last correction, and the half-radius anchor. -/
theorem restore_frame_partition_outgoing {L d m : ℕ} (hL : 1 ≤ L) {o : Site}
    {r h : ℝ} (hr : 0 < r) (hh : h < 1 / 16) {s s₁₆ : ℕ} (hs : 0 < s)
    (hrs : r = 2 * s * L) (hr₁₆ : r = 16 * s₁₆ * L)
    {σ : ℤ} (hσ : 1 ≤ σ) (hσr : h * r = (σ : ℝ) * L)
    (μ : PtNorm 1) (t : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (l : Fin 2)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hbox : ∀ i, edgesWithin L (box i) ⊆
      layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i))
    (hrows : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (K : ℝ) (hK : 1 ≤ K) (hy₁ : |y₁ (clsOf l)| ≤ K) (hy₂ : |y₂ (clsOf l)| ≤ K)
    (hy₃ : |y₃| ≤ K) (hy₄ : |y₄| ≤ K) :
    let U := scaledU (siteVertex L d o) r
    let Y := scaledY μ t (siteVertex L d o) r
    let p := (o.1 : ℤ) + σ
    let a := scaledCut L r o (1 / 8)
    let b := scaledCut L r o (7 / 16)
    let c := scaledCut L r o (1 / 2)
    let j := (o.1 : ℤ) + 2 * s
    IsLayeredWalk L ((o.1 : ℤ) + 1) j (W.post.take a₂) ∧ (∀ i, ¬ VisitsBox L (box i) (W.post.take
    a₂)) ∧
    (1 / 2 ≤ U (W.post.getVert a₂) ∧ U (W.post.getVert a₂) ≤ 1 / 2 + εv) ∧
    |Y (W.post.getVert a₂) - y₃| ≤ εv + (2 * K) * (2 * εv) ∧
    (o.1 : ℤ) + 1 ≤ p ∧ p ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    ∃ (yp ya yb yc : ℤ)
      (hole : (latticeGraph 1).Walk (cutSite L ((o.1 : ℤ) + 1) (W.y₂ - boolShift d κ.dispNext))
        (cutSite L p yp))
      (adjust : (latticeGraph 1).Walk (cutSite L p yp) (cutSite L a ya))
      (keep : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
      (last : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L c yc))
      (trim : (latticeGraph 1).Walk (cutSite L c yc) (W.post.getVert a₂)),
      W.post.take a₂ = hole.append (adjust.append (keep.append (last.append trim))) ∧
      IsLayeredWalk L ((o.1 : ℤ) + 1) p hole ∧ IsLayeredWalk L p a adjust ∧
      IsLayeredWalk L a b keep ∧ IsLayeredWalk L b c last ∧ IsLayeredWalk L c j trim ∧
      (∀ x, a ≤ layerOf L x → layerOf L x < b →
        (x ∈ walkEdgeSet W.post ↔ x ∈ walkEdgeSet keep)) ∧ walkCutHeight L p W.post = yp := by
  intro U Y p a b c j
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have ha (y : ℤ) : U (cutSite L a y) = 1 / 8 := by
    simpa only [show ((2 : ℤ) : ℝ) / 16 = 1 / 8 by norm_num] using
      restore_time_grid_cut (d := d) hL₀ o hr hr₁₆ 2 y
  have hb (y : ℤ) : U (cutSite L b y) = 7 / 16 := by
    simpa only [show ((7 : ℤ) : ℝ) / 16 = 7 / 16 by norm_num] using
      restore_time_grid_cut (d := d) hL₀ o hr hr₁₆ 7 y
  have hc (y : ℤ) : U (cutSite L c y) = 1 / 2 := by
    simpa only [show ((8 : ℤ) : ℝ) / 16 = 1 / 2 by norm_num] using
      restore_time_grid_cut (d := d) hL₀ o hr hr₁₆ 8 y
  have hp (y : ℤ) : U (cutSite L p y) = h := (restore_time_hole_faces (d := d) o hr hσr y).2
  obtain ⟨_, _, _, _, _, _, hd, hnd⟩ :=
    restore_frame_box_free hL hs hrs μ t S Hs εv box _ _ _ _ _ _ _ _
      ω W l hbox hrows
  obtain ⟨_, _, _, _, _, ht, _, hy, _, _, _, _⟩ :=
    restore_frame_endpoint_control hL hs hrs μ t S Hs εv box _ _ _ _ _ _ _ _
      ω W l hrows K hK hy₁ hy₂ hy₃ hy₄
  have hpost := (restore_frame_outer_core_faces hL hrs μ t S Hs εv box _ _ _ _ _ _ _ _
    ω W l hrows).2
  have hpa : p ≤ a := (restore_cut_le_iff_time hL hr (siteVertex L d o) p a 0 0).mp
    (by change U (cutSite L p 0) ≤ U (cutSite L a 0); rw [hp, ha]; linarith only [hh])
  have hab : a ≤ b := (restore_cut_le_iff_time hL hr (siteVertex L d o) a b 0 0).mp
    (by change U (cutSite L a 0) ≤ U (cutSite L b 0); rw [ha, hb]; norm_num)
  have hbc : b ≤ c := (restore_cut_le_iff_time hL hr (siteVertex L d o) b c 0 0).mp
    (by change U (cutSite L b 0) ≤ U (cutSite L c 0); rw [hb, hc]; norm_num)
  have hip : (o.1 : ℤ) + 1 ≤ p := by dsimp [p]; omega
  have hcol : c * L ≤ (W.post.getVert a₂).1 :=
    (restore_scaledU_le_iff (siteVertex L d o) (cutSite L c 0) (W.post.getVert a₂) hr).mp
      (by change U (cutSite L c 0) ≤ U (W.post.getVert a₂); rw [hc]; exact ht.1)
  exact ⟨hd, hnd, ht, hy, hip, hpa, hab, hbc,
    restore_outgoing_core_pieces hL W.post a₂ hd hpost hip hpa hab hbc hcol⟩

end FPPCurvature
