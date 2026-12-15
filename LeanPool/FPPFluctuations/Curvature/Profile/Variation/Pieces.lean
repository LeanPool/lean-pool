/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Cell
public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Heights
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! The disjoint walk family includes the suffix after the first visit to the final column. -/

@[expose] public section

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal BigOperators

namespace FPPCurvature

/-- Consecutive subwalks cut at the indices `J`, including the remaining terminal segment. -/
def variationPieces {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) {m : ℕ}
    (J : Fin (m + 1) → ℕ) (hJ : Monotone J) : Fin (m + 1) → VariationWalk :=
  Fin.lastCases ⟨π.getVert (J (Fin.last m)), y, π.drop (J (Fin.last m))⟩
    (fun j => ⟨π.getVert (J j.castSucc), π.getVert (J j.succ),
      scLargeLowerSegment π (hJ j.castSucc_le_succ)⟩)

theorem variation_pieces_disjoint {x y : Vertex 1} {π : (latticeGraph 1).Walk x y} (hp : π.IsPath)
    {m : ℕ} (J : Fin (m + 1) → ℕ) (hJ : Monotone J) (hL : J (Fin.last m) ≤ π.length) :
    Pairwise (fun i j => List.Disjoint (variationPieces π J hJ i).2.2.edges
      (variationPieces π J hJ j).2.2.edges) := by
  have hedge (j : Fin m) : List.Disjoint
      (scLargeLowerSegment π (hJ j.castSucc_le_succ)).edges (π.drop (J (Fin.last m))).edges := by
    have hh := variation_segment_edges_disjoint hp (hJ j.castSucc_le_succ)
      (hJ (Fin.le_last j.succ)) hL
    have he : (scLargeLowerSegment π hL).edges = (π.drop (J (Fin.last m))).edges := by
      rw [scLargeLowerSegment, Walk.edges_copy, Walk.edges_take, List.take_of_length_le]
      simp only [Walk.edges_drop, List.length_drop, Walk.length_edges, le_refl]
    rwa [he] at hh
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j =>
      simp only [variationPieces]
      rw [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact (hedge j).symm
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [variationPieces]
      rw [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact hedge i
    | cast j =>
      simp only [variationPieces]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      rcases lt_or_gt_of_ne (fun h => hij (congrArg Fin.castSucc h)) with h | h
      · exact variation_segment_edges_disjoint hp (hJ i.castSucc_le_succ)
          (hJ (show i.succ ≤ j.castSucc from h)) (hJ j.castSucc_le_succ)
      · exact (variation_segment_edges_disjoint hp (hJ j.castSucc_le_succ)
          (hJ (show j.succ ≤ i.castSucc from h)) (hJ i.castSucc_le_succ)).symm

theorem variation_pieces_cell (μ : PtNorm 1) (t l h : ℝ)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) {m : ℕ}
    (J : Fin (m + 1) → ℕ) (hJ : Monotone J) (cut : Fin (m + 1) → ℤ)
    (hy : y.1 = cut (Fin.last m))
    (hcut : ∀ i, (π.getVert (J i)).1 = cut i) (hw : 0 < scaleW μ l t)
    (i : Fin (m + 1)) :
    variationPieces π J hJ i ∈ variationCell μ t l (cut i)
      (h + (⌊lineOffset t h (π.getVert (J i)) / scaleW μ l t⌋ : ℝ) * scaleW μ l t)
      (Fin.lastCases 0 (fun j : Fin m => (cut j.succ : ℝ) - cut j.castSucc) i) := by
  have hoff : lineOffset t 0 (π.getVert (J i)) = h + lineOffset t h (π.getVert (J i)) := by
    unfold lineOffset
    ring
  have hc := variation_height_mem_cell hw (lineOffset t h (π.getVert (J i)))
  have hb₁ := add_le_add_right hc.1 h
  have hb₂ := add_le_add_right hc.2 h
  rw [← hoff] at hb₁ hb₂
  induction i using Fin.lastCases with
  | last =>
    simp only [variationPieces, Fin.lastCases_last, variationCell]
    change (↑(π.getVert (J (Fin.last m))).1 : ℝ) = _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ = _
    rw [hcut, Prod.fst_sub, hy, hcut, sub_self, Int.cast_zero]
    exact ⟨rfl, hb₁, by linarith only [hb₂], rfl⟩
  | cast j =>
    simp only [variationPieces, Fin.lastCases_castSucc, variationCell]
    change (↑(π.getVert (J j.castSucc)).1 : ℝ) = _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ = _
    rw [hcut, Prod.fst_sub, hcut, hcut, Int.cast_sub]
    exact ⟨rfl, hb₁, by linarith only [hb₂], rfl⟩

theorem variation_piece_score (μ : PtNorm 1) (t l h c : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) {m : ℕ}
    (J : Fin (m + 1) → ℕ) (hJ : Monotone J) (j : Fin m) :
    variationScore μ t l c (variationPieces π J hJ j.castSucc)
        (walkCost ω (variationPieces π J hJ j.castSucc).2.2 : ℝ) =
      max 0 (-(segmentCost ω π (J j.castSucc) (J j.succ) -
        tangentLine μ t (deriv (slopeCost μ) t) (π.getVert (J j.succ) - π.getVert (J j.castSucc))) /
          scaleR μ l t + c * |lineOffset t h (π.getVert (J j.succ)) -
            lineOffset t h (π.getVert (J j.castSucc))| / scaleW μ l t) := by
  rw [variationPieces, Fin.lastCases_castSucc]
  simp only [variationScore, variation_cost_segment, lineOffset_sub, neg_sub]

theorem variation_tail_score (μ : PtNorm 1) (t l c : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) {m : ℕ}
    (J : Fin (m + 1) → ℕ) (hJ : Monotone J) (hc : 0 < c) (hw : 0 < scaleW μ l t) :
    max 0 (-reducedCost μ t (deriv (slopeCost μ) t) ω (π.drop (J (Fin.last m))) / scaleR μ l t) ≤
      variationScore μ t l c (variationPieces π J hJ (Fin.last m))
        (walkCost ω (variationPieces π J hJ (Fin.last m)).2.2 : ℝ) := by
  rw [variationPieces, Fin.lastCases_last]
  simp only [variationScore, reducedCost, neg_sub]
  exact max_le_max le_rfl (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hc.le (abs_nonneg _)) hw.le))

end FPPCurvature
