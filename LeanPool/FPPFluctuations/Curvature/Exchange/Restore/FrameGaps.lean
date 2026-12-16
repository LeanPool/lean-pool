/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Segments
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Unchanged
import Mathlib.Tactic.FinCases

/-! The two short joins between rows and the ordinary pieces of the option core avoid all row
boxes. These are the portions evaluated in the field with the pasted shell tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Layer intervals for the row pieces after the marked radius has been aligned with the cuts. -/
theorem restore_frame_row_layers {L : ℕ} (hL : 0 < L) (o : Site) (s : ℕ) {r : ℝ}
    (hr : r = 2 * s * L) :
    (∀ i : Fin 4, rowCut L r o i =
      (o.1 : ℤ) + (![(-4 : ℤ), -2, 1, 2] : Fin 4 → ℤ) i * s) ∧
    (∀ i : Fin 4, rowCut L r o i + rowLayers L r i =
      (o.1 : ℤ) + (![(-2 : ℤ), -1, 2, 4] : Fin 4 → ℤ) i * s) := by
  subst r
  refine ⟨fun i => (outside_row_geometry hL o s i).1, fun i => ?_⟩
  rw [(outside_row_geometry hL o s i).1, (outside_row_geometry hL o s i).2]
  fin_cases i <;> norm_num <;> omega

/-- The box-free ordinary gaps of a frame, with dyadic bounds on their layers. -/
theorem restore_frame_box_free {L d m : ℕ} (hL : 1 ≤ L) {o : Site} {r : ℝ} {s : ℕ}
    (hs : 0 < s) (hr : r = 2 * s * L)
    (μ : PtNorm 1) (t : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (l : Fin 2)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hbox : ∀ i, edgesWithin L (box i) ⊆
      layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i))
    (hrows : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) :
    let ljoin := (W.pre.drop b₀).take (a₁ - b₀)
    let rjoin := (W.post.drop b₂).take (a₃ - b₂)
    IsLayeredWalk L ((o.1 : ℤ) - 4 * s) ((o.1 : ℤ) - s) ljoin ∧
    (∀ i, ¬ VisitsBox L (box i) ljoin) ∧
    IsLayeredWalk L ((o.1 : ℤ) + s) ((o.1 : ℤ) + 4 * s) rjoin ∧
    (∀ i, ¬ VisitsBox L (box i) rjoin) ∧
    IsLayeredWalk L ((o.1 : ℤ) - 2 * s) o.1 (W.pre.drop b₁) ∧
    (∀ i, ¬ VisitsBox L (box i) (W.pre.drop b₁)) ∧
    IsLayeredWalk L ((o.1 : ℤ) + 1) ((o.1 : ℤ) + 2 * s) (W.post.take a₂) ∧
    (∀ i, ¬ VisitsBox L (box i) (W.post.take a₂)) := by
  intro ljoin rjoin
  obtain ⟨hstart, hend⟩ := restore_frame_row_layers hL o s hr
  obtain ⟨h₀₁, h₂₃, h₀, h₁, h₂, h₃⟩ := hrows
  obtain ⟨ha₀, hb₀, hl₀, _, _, _, _, hn₀, _, _, _, _, _⟩ := h₀
  obtain ⟨ha₁, hb₁, hl₁, _, _, _, hn₁, hn₁', _, _, _, _, _⟩ := h₁
  obtain ⟨ha₂, hb₂, hl₂, _, _, _, hn₂, hn₂', _, _, _, _, _⟩ := h₂
  obtain ⟨ha₃, hb₃, hl₃, _, _, _, hn₃, _, _, _, _, _, _⟩ := h₃
  have hp₀ := restore_after_row_layered W.pre W.pre_layered ha₀ hb₀ hl₀
  have hp₁ := restore_before_row_layered W.pre W.pre_layered ha₁ hb₁ hl₁
  have hp₂ := restore_after_row_layered W.post W.post_layered ha₂ hb₂ hl₂
  have hp₃ := restore_before_row_layered W.post W.post_layered ha₃ hb₃ hl₃
  have hg₁ := restore_gap_layered W.pre h₀₁ hp₁ hp₀
  have hg₂ := restore_gap_layered W.post h₂₃ hp₃ hp₂
  have hc₁ := restore_after_row_layered W.pre W.pre_layered ha₁ hb₁ hl₁
  have hc₂ := restore_before_row_layered W.post W.post_layered ha₂ hb₂ hl₂
  rw [hend, hstart] at hg₁ hg₂
  rw [hstart] at hc₁
  rw [hend] at hc₂
  norm_num at hg₁ hg₂ hc₁ hc₂
  refine ⟨hg₁, ?_, hg₂, ?_, hc₁, ?_, hc₂, ?_⟩
  · intro i
    fin_cases i
    · exact restore_noVisitsBox_of_dart_subset (restore_gap_darts W.pre h₀₁).2 hn₀
    · exact restore_noVisitsBox_of_dart_subset (restore_gap_darts W.pre h₀₁).1 hn₁
    all_goals
      apply restore_noVisitsBox_of_layer_disjoint _ hg₁ _ (hbox _)
      rw [hend, hstart]
      first | (norm_num; done) | (norm_num; omega)
  · intro i
    fin_cases i
    · apply restore_noVisitsBox_of_layer_disjoint _ hg₂ _ (hbox _)
      rw [hend, hstart]
      norm_num
      omega
    · apply restore_noVisitsBox_of_layer_disjoint _ hg₂ _ (hbox _)
      rw [hend, hstart]
      norm_num
    · exact restore_noVisitsBox_of_dart_subset (restore_gap_darts W.post h₂₃).2 hn₂'
    · exact restore_noVisitsBox_of_dart_subset (restore_gap_darts W.post h₂₃).1 hn₃
  · intro i
    fin_cases i
    · apply restore_noVisitsBox_of_layer_disjoint _ hc₁ _ (hbox _)
      rw [hend, hstart]
      norm_num
    · exact hn₁'
    all_goals
      apply restore_noVisitsBox_of_layer_disjoint _ hc₁ _ (hbox _)
      rw [hend, hstart]
      norm_num
  · intro i
    fin_cases i
    · apply restore_noVisitsBox_of_layer_disjoint _ hc₂ _ (hbox _)
      rw [hend, hstart]
      norm_num
      omega
    · apply restore_noVisitsBox_of_layer_disjoint _ hc₂ _ (hbox _)
      rw [hend, hstart]
      norm_num
    · exact hn₂
    · apply restore_noVisitsBox_of_layer_disjoint _ hc₂ _ (hbox _)
      rw [hend, hstart]
      norm_num

end FPPCurvature
