/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FramePartition
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.OldCoreBounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.DiscardedCost
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.LocalEstimates
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RemovedPieces
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.HoleMotion
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Unchanged
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CoreSupport
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutTimes
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Trim the old option core and discard the old hole, retaining bounds on their cost and motion. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Trimming the option to the witness cuts and removing its old hole retains five ordinary
pieces. Their costs and the three endpoint errors are controlled on the common short scale. -/
theorem restore_trimmed_option_core {L d m : ℕ} (hL : 1 ≤ L) {o : Site}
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
    (hy₃ : |y₃| ≤ K) (hy₄ : |y₄| ≤ K)
    (τ : Config 1) (htangent : ∀ x, kernelPrice μ t x = tangentLine μ t (deriv (slopeCost μ) t) x)
    {A A' B B' C₂ T : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hQ : 0 ≤ scaleR μ r t)
    (hW : 0 < scaleW μ r t) (hB : 2 ≤ B) (hC₂B : C₂ ≤ B) (hBB' : B ≤ B')
    (hT : T + 2 * A ≤ B') (hₕ : 0 ≤ h) (he : 0 ≤ εv) (hv₁ : 2 * h + εv ≤ 1)
    (hLh : (L : ℝ) / r ≤ h) :
    let O := siteVertex L d o
    let U := scaledU O r
    let Y := scaledY μ t O r
    let a := scaledCut L r o (-1 / 2)
    let b := scaledCut L r o (-7 / 16)
    let n := (o.1 : ℤ) - σ
    let p := (o.1 : ℤ) + σ
    let u := scaledCut L r o (1 / 8)
    let v := scaledCut L r o (7 / 16)
    let z := scaledCut L r o (1 / 2)
    let Q := scaleR μ r t
    let δ := h + εv + (L : ℝ) / r
    let gap := 2 * h + εv
    let power := (2 : ℝ) ^ (1 / 20 : ℝ) * δ ^ (1 / 20 : ℝ)
    let core := kernelCost μ t τ (W.pre.drop b₁) + kernelCost μ t τ W.mid +
      kernelCost μ t τ (W.post.take a₂)
    (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length → |Y (W.pre.getVert m)| ≤ C₂) →
    (∀ x ∈ W.mid.support, |Y x| ≤ C₂) → (∀ m : ℕ, m ≤ a₂ → |Y (W.post.getVert m)| ≤ C₂) →
    core ≤ T * Q →
    (∀ (i j : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i j q →
      (|U x| ≤ B ∧ |Y x| ≤ B) → (|U y| ≤ B ∧ |Y y| ≤ B) →
      -(A * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) τ q ∧
      (∀ w : ℝ, w ≤ 1 → |U y - U x| ≤ w →
      -(A * (w + (L : ℝ) / r) ^ (1 / 20 : ℝ) * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) τ q)) →
    (∀ (i j : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i j q →
      (|U x| ≤ B' ∧ |Y x| ≤ B') → (|U y| ≤ B' ∧ |Y y| ≤ B') →
      reducedCost μ t (deriv (slopeCost μ) t) τ q ≤ B' * Q →
      ∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |U (q.getVert j) - U (q.getVert i)| ≤ gap →
        |Y (q.getVert j) - Y (q.getVert i)| ≤ A' * (gap + (L : ℝ) / r) ^ (1 / 20 : ℝ)) →
    a ≤ b ∧ b ≤ n ∧ n ≤ o.1 ∧ (o.1 : ℤ) + 1 ≤ p ∧ p ≤ u ∧ u ≤ v ∧ v ≤ z ∧
    ∃ (ya yb yn yp yu yv yz : ℤ)
      (first : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
      (left : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L n yn))
      (adjust : (latticeGraph 1).Walk (cutSite L p yp) (cutSite L u yu))
      (right : (latticeGraph 1).Walk (cutSite L u yu) (cutSite L v yv))
      (last : (latticeGraph 1).Walk (cutSite L v yv) (cutSite L z yz)),
    IsLayeredWalk L a b first ∧ IsLayeredWalk L b n left ∧ IsLayeredWalk L p u adjust ∧
    IsLayeredWalk L u v right ∧ IsLayeredWalk L v z last ∧
    (∀ i, ¬ VisitsBox L (box i) first ∧ ¬ VisitsBox L (box i) left ∧ ¬ VisitsBox L (box i) adjust ∧
      ¬ VisitsBox L (box i) right ∧ ¬ VisitsBox L (box i) last) ∧
    (∀ x, x ∈ first.support ∨ x ∈ left.support ∨ x ∈ adjust.support ∨
      x ∈ right.support ∨ x ∈ last.support → |Y x| ≤ C₂) ∧
    (∀ x, b ≤ layerOf L x → layerOf L x < n →
      (x ∈ walkEdgeSet W.pre ↔ x ∈ walkEdgeSet left)) ∧
    (∀ x, u ≤ layerOf L x → layerOf L x < v →
      (x ∈ walkEdgeSet W.post ↔ x ∈ walkEdgeSet right)) ∧
    walkCutHeight L n W.pre = yn ∧ walkCutHeight L p W.post = yp ∧
    |Y (cutSite L a ya) - y₂ (clsOf l)| ≤ A' * power + (εv + (2 * K) * (2 * εv)) ∧
    |Y (cutSite L z yz) - y₃| ≤ A' * power + (εv + (2 * K) * (2 * εv)) ∧
    |Y (cutSite L p yp) - Y (cutSite L n yn)| ≤ 3 * (A' * power) + 2 * (d / scaleW μ r t) ∧
    kernelCost μ t τ first + kernelCost μ t τ left + kernelCost μ t τ adjust +
      kernelCost μ t τ right + kernelCost μ t τ last ≤ core + 5 * (A * power * Q) := by
  intro O U Y a b n p u v z Q δ gap power core hyL hyM hyR hcore hshort hmotion
  obtain ⟨hpre, hnoL, hb₁, htL, hanchorL, hab, hbn, hni,
    ya, yb, yn, trimL, first, left, holeL, hsplitL, htrimL, hfirst, hleft, hholeL, hbandL, hcutL⟩ :=
    restore_frame_partition_incoming hL hr hh hs hrs hr₁₆ hσ hσr μ t S Hs εv
      box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω W l hbox hrows K hK hy₁ hy₂ hy₃ hy₄
  obtain ⟨hpost, hnoR, htR, hanchorR, hip, hpu, huv, hvz,
    yp, yu, yv, yz, holeR, adjust, right, last, trimR, hsplitR, hholeR, hadjust, hright, hlast,
    htrimR, hbandR, hcutR⟩ :=
    restore_frame_partition_outgoing hL hr hh hs hrs hr₁₆ hσ hσr μ t S Hs εv
      box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω W l hbox hrows K hK hy₁ hy₂ hy₃ hy₄
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr : 0 ≤ (L : ℝ) / r := div_nonneg hL₀.le hr.le
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith only [hₕ, he, hLr]
  have hgap : 0 ≤ gap + (L : ℝ) / r := by dsimp [gap]; linarith only [hₕ, he, hLr]
  have hgapδ : gap + (L : ℝ) / r ≤ 2 * δ := by dsimp [gap, δ]; linarith only [he, hLr]
  have heg : εv ≤ 1 := by linarith only [hv₁, hₕ]
  have hh₁ : h ≤ 1 := by linarith only [hh]
  obtain ⟨hmL, hmM, hmR⟩ :=
    restore_old_core_controls μ t r h εv o τ W b₁ a₂ hpre hpost hb₁ hLr hLh
      hₕ hh₁ he heg htangent hQ hB hC₂B hBB' hT hA' htL htR hyL hyM hyR hcore
      (fun i j x y q hq hx hy => (hshort i j x y q hq hx hy).1) hmotion
  have hU₀ (y : ℤ) : U (cutSite L o.1 y) = 0 := by
    change scaledU (siteVertex L d o) r (cutSite L o.1 y) = _
    rw [sep_scaledU_cutSite, sub_self, Int.cast_zero, zero_mul, zero_div]
  have hU₁ (y : ℤ) : U (cutSite L ((o.1 : ℤ) + 1) y) = (L : ℝ) / r := by
    change scaledU (siteVertex L d o) r (cutSite L ((o.1 : ℤ) + 1) y) = _
    rw [sep_scaledU_cutSite, show (o.1 : ℤ) + 1 - o.1 = 1 by omega, Int.cast_one, one_mul]
  have ha (y : ℤ) : U (cutSite L a y) = -1 / 2 := by
    simpa only [show ((-8 : ℤ) : ℝ) / 16 = -1 / 2 by norm_num] using
      restore_time_grid_cut (d := d) hL₀ o hr hr₁₆ (-8) y
  have hz (y : ℤ) : U (cutSite L z y) = 1 / 2 := by
    simpa only [show ((8 : ℤ) : ℝ) / 16 = 1 / 2 by norm_num] using
      restore_time_grid_cut (d := d) hL₀ o hr hr₁₆ 8 y
  have hn (y : ℤ) : U (cutSite L n y) = -h := (restore_time_hole_faces (d := d) o hr hσr y).1
  have hp (y : ℤ) : U (cutSite L p y) = h := (restore_time_hole_faces (d := d) o hr hσr y).2
  obtain ⟨hTL, hHL, hM, hHR, hTR⟩ := restore_five_short_gaps hₕ he hLr hLh htL htR
  have hsTL (x) (hx : x ∈ trimL.support) : x ∈ (W.pre.drop b₁).support := by
    rw [hsplitL, Walk.mem_support_append_iff]
    exact Or.inl hx
  have hsHL (x) (hx : x ∈ holeL.support) : x ∈ (W.pre.drop b₁).support := by
    rw [hsplitL, Walk.mem_support_append_iff, Walk.mem_support_append_iff,
    Walk.mem_support_append_iff]
    exact Or.inr (Or.inr (Or.inr hx))
  have hsHR (x) (hx : x ∈ holeR.support) : x ∈ (W.post.take a₂).support := by
    rw [hsplitR, Walk.mem_support_append_iff]
    exact Or.inl hx
  have hsTR (x) (hx : x ∈ trimR.support) : x ∈ (W.post.take a₂).support := by
    rw [hsplitR, Walk.mem_support_append_iff, Walk.mem_support_append_iff,
    Walk.mem_support_append_iff,
      Walk.mem_support_append_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
  have hbTL : |U (cutSite L a ya) - U (W.pre.getVert b₁)| ≤ gap := by rw [ha]; exact hTL
  have hbHL : |U (cutSite L o.1 W.y₁) - U (cutSite L n yn)| ≤ gap := by rw [hU₀, hn]; exact hHL
  have hbM : |U (cutSite L ((o.1 : ℤ) + 1) W.y₂) -
      U (cutSite L o.1 (W.y₁ - boolShift d κ.dispCut))| ≤ gap := by rw [hU₀, hU₁]; exact hM
  have hbHR : |U (cutSite L p yp) - U (cutSite L ((o.1 : ℤ) + 1) (W.y₂ - boolShift d κ.dispNext))| ≤
      gap := by rw [hp, hU₁]; exact hHR
  have hbTR : |U (W.post.getVert a₂) - U (cutSite L z yz)| ≤ gap := by rw [hz]; exact hTR
  have hmotionL :=
    hmL _ (hsTL _ (Walk.start_mem_support _)) _ (hsTL _ (Walk.end_mem_support _)) hbTL
  have hmotionR :=
    hmR _ (hsTR _ (Walk.start_mem_support _)) _ (hsTR _ (Walk.end_mem_support _)) hbTR
  have hhL := hmL _ (hsHL _ (Walk.start_mem_support _)) _ (hsHL _ (Walk.end_mem_support _)) hbHL
  have hhM := hmM _ (Walk.start_mem_support _) _ (Walk.end_mem_support _) hbM
  have hhR := hmR _ (hsHR _ (Walk.start_mem_support _)) _ (hsHR _ (Walk.end_mem_support _)) hbHR
  have hOldHole := restore_option_hole_height μ t r O W (cutSite L n yn) (cutSite L p yp)
    hW (A' * power) (A' * power) (A' * power) hhL hhM hhR
  have htrimL' : |Y (cutSite L a ya) - y₂ (clsOf l)| ≤ A' * power + (εv + (2 * K) * (2 * εv)) :=
    (abs_sub_le _ (Y (W.pre.getVert b₁)) _).trans (add_le_add hmotionL hanchorL)
  have htrimR' : |Y (cutSite L z yz) - y₃| ≤ A' * power + (εv + (2 * K) * (2 * εv)) :=
    (abs_sub_le _ (Y (W.post.getVert a₂)) _).trans
      (add_le_add (by rwa [abs_sub_comm]) hanchorR)
  have hYL := restore_drop_support_height W.pre b₁ hb₁ Y C₂ hyL
  have hYR := restore_take_support_height W.post a₂ Y C₂ hyR
  let InSq := fun x : Vertex 1 => |U x| ≤ B ∧ |Y x| ≤ B
  have hs₀ (x : Vertex 1) (hx : |U x| ≤ B) (hy : |Y x| ≤ C₂) : InSq x :=
    ⟨hx, hy.trans hC₂B⟩
  have hUtrimL : |U (W.pre.getVert b₁)| ≤ B :=
    abs_le.mpr ⟨by linarith only [htL.1, heg, hB], by linarith only [htL.2, hB]⟩
  have hUtrimR : |U (W.post.getVert a₂)| ≤ B :=
    abs_le.mpr ⟨by linarith only [htR.1, hB], by linarith only [htR.2, heg, hB]⟩
  have hUa (y) : |U (cutSite L a y)| ≤ B := by rw [ha]; norm_num; linarith only [hB]
  have hUz (y) : |U (cutSite L z y)| ≤ B := by rw [hz]; norm_num; linarith only [hB]
  have hUn (y) : |U (cutSite L n y)| ≤ B := by rw [hn, abs_neg, abs_of_nonneg hₕ]; linarith only
  [hh₁, hB]
  have hUp (y) : |U (cutSite L p y)| ≤ B := by rw [hp, abs_of_nonneg hₕ]; linarith only [hh₁, hB]
  have hU0 (y) : |U (cutSite L o.1 y)| ≤ B := by rw [hU₀, abs_zero]; linarith only [hB]
  have hU1 (y) : |U (cutSite L ((o.1 : ℤ) + 1) y)| ≤ B :=
    by rw [hU₁, abs_of_nonneg hLr]; linarith only [hLh, hh₁, hB]
  have htest (i j : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y)
      (hq : IsLayeredWalk L i j q) (hx : InSq x) (hy : InSq y) (ht : |U y - U x| ≤ gap) :
      -(A * power * Q) ≤ kernelCost μ t τ q :=
    restore_discarded_piece_bound q hq hQ htangent hA hδ hgap hgapδ hv₁ ht hx hy hshort
  have hdiscard :=
    restore_discard_partition_costs μ t τ trimL first left holeL W.mid holeR adjust right last trimR
      htrimL hholeL W.mid_layered hholeR htrimR U InSq (A * power * Q) gap
    (hs₀ _ hUtrimL (hYL _ (hsTL _ (Walk.start_mem_support _))))
    (hs₀ _ (hUa ya) (hYL _ (hsTL _ (Walk.end_mem_support _))))
    (hs₀ _ (hUn yn) (hYL _ (hsHL _ (Walk.start_mem_support _))))
    (hs₀ _ (hU0 W.y₁) (hYL _ (hsHL _ (Walk.end_mem_support _))))
    (hs₀ _ (hU0 _) (hyM _ (Walk.start_mem_support _)))
    (hs₀ _ (hU1 _) (hyM _ (Walk.end_mem_support _)))
    (hs₀ _ (hU1 _) (hYR _ (hsHR _ (Walk.start_mem_support _))))
    (hs₀ _ (hUp yp) (hYR _ (hsHR _ (Walk.end_mem_support _))))
    (hs₀ _ (hUz yz) (hYR _ (hsTR _ (Walk.start_mem_support _))))
    (hs₀ _ hUtrimR (hYR _ (hsTR _ (Walk.end_mem_support _))))
    htest hbTL hbHL hbM hbHR hbTR
  refine ⟨hab, hbn, hni, hip, hpu, huv, hvz, ya, yb, yn, yp, yu, yv, yz,
    first, left, adjust, right, last, hfirst, hleft, hadjust, hright, hlast, ?_, ?_,
    hbandL, hbandR, hcutL, hcutR, htrimL', htrimR', ?_, ?_⟩
  · intro j
    refine ⟨restore_noVisitsBox_of_dart_subset (p := W.pre.drop b₁) ?_ (hnoL j),
      restore_noVisitsBox_of_dart_subset (p := W.pre.drop b₁) ?_ (hnoL j),
      restore_noVisitsBox_of_dart_subset (p := W.post.take a₂) ?_ (hnoR j),
      restore_noVisitsBox_of_dart_subset (p := W.post.take a₂) ?_ (hnoR j),
      restore_noVisitsBox_of_dart_subset (p := W.post.take a₂) ?_ (hnoR j)⟩
    · intro x hx
      simp only [hsplitL, Walk.darts_append, List.mem_append]
      exact Or.inr (Or.inl hx)
    · intro x hx
      simp only [hsplitL, Walk.darts_append, List.mem_append]
      exact Or.inr (Or.inr (Or.inl hx))
    · intro x hx
      simp only [hsplitR, Walk.darts_append, List.mem_append]
      exact Or.inr (Or.inl hx)
    · intro x hx
      simp only [hsplitR, Walk.darts_append, List.mem_append]
      exact Or.inr (Or.inr (Or.inl hx))
    · intro x hx
      simp only [hsplitR, Walk.darts_append, List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
  · intro x hx
    rcases hx with hx | hx | hx | hx | hx
    · apply hYL
      simp only [hsplitL, Walk.mem_support_append_iff]
      exact Or.inr (Or.inl hx)
    · apply hYL
      simp only [hsplitL, Walk.mem_support_append_iff]
      exact Or.inr (Or.inr (Or.inl hx))
    · apply hYR
      simp only [hsplitR, Walk.mem_support_append_iff]
      exact Or.inr (Or.inl hx)
    · apply hYR
      simp only [hsplitR, Walk.mem_support_append_iff]
      exact Or.inr (Or.inr (Or.inl hx))
    · apply hYR
      simp only [hsplitR, Walk.mem_support_append_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
  · linarith only [hOldHole]
  · dsimp only [core]
    rw [hsplitL, hsplitR]
    exact hdiscard

end FPPCurvature
