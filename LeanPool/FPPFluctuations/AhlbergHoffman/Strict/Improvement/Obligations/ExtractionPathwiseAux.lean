/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndpointColumn
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalBasic
import Mathlib.Tactic

/-!
# Helper lemmas for `extraction_pathwise`

The assembly of `extraction_pathwise` uses the endpoint column estimate `endpointColumn` in the form
needed for
the last column `j_n = ⌊ξ₁(z₁/n) + ½⌋` of the nearest vertex `z₁` of `n N e`, uniformly over the two
orientations
`(e, e') = (a, b)` and `(b, a)` of the face (the statement of `endpointColumn` is for one fixed
orientation):

* `column_uniform`: one threshold `δ₀` and one `N₁` for both orientations; the column `j_n` of
`nearestVertex (n N e)` lies
  in `[N / 4, 4 N]` for every geometry in the `δ₀`-neighborhood of the endpoints and every `N ≥ N₁`.
* `nearFaceEndpoints_of_orientation`: the hypotheses on `‖frameV g - e‖, ‖frameW g - e'‖` give
`NearFaceEndpoints`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionPathwiseAux

/-- The endpoint column estimate, uniformly over both orientations of the face (`endpointColumn`,
for the nearest
vertex of `n N e`). -/
theorem column_uniform (μ : PlaneNorm) (f : FlatFace μ) :
    ∃ (δ₀ : ℝ) (N₁ : ℕ), 0 < δ₀ ∧ ∀ g : RoadGeometry f, ∀ e e' : Plane,
      ((e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) → ‖frameV g - e‖ ≤ δ₀ → ‖frameW g - e'‖ ≤ δ₀ →
      ∀ (n : ℕ+) (N : ℕ), N₁ ≤ N →
        (N : ℝ) / 4 ≤ (⌊abPos g n (nearestVertex (((n : ℝ) * (N : ℝ)) • e)) 0 + 1 / 2⌋₊ : ℝ) ∧
        (⌊abPos g n (nearestVertex (((n : ℝ) * (N : ℝ)) • e)) 0 + 1 / 2⌋₊ : ℝ) ≤ 4 * (N : ℝ) := by
  obtain ⟨δa, Na, hδa, ha⟩ := endpointColumn μ f f.a f.b (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨δb, Nb, hδb, hb⟩ := endpointColumn μ f f.b f.a (Or.inr ⟨rfl, rfl⟩)
  refine ⟨min δa δb, max Na Nb, lt_min hδa hδb, ?_⟩
  intro g e e' hee hv hw n N hN
  rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha g (hv.trans (min_le_left _ _)) (hw.trans (min_le_left _ _)) n N
      ((le_max_left _ _).trans hN) _ (ExtractionCoarseAux.nearest_norm_le _)
  · exact hb g (hv.trans (min_le_right _ _)) (hw.trans (min_le_right _ _)) n N
      ((le_max_right _ _).trans hN) _ (ExtractionCoarseAux.nearest_norm_le _)

/-- A geometry whose frame vectors are within `δ` of the endpoints `(e, e')` of the face, in either
orientation, is in the
`δ`-neighborhood of the endpoints. -/
theorem nearFaceEndpoints_of_orientation {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (e e'
: Plane) (δ : ℝ)
    (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) (hv : ‖frameV g - e‖ ≤ δ) (hw : ‖frameW g -
    e'‖ ≤ δ) :
    NearFaceEndpoints δ g := by
  rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hv, hw⟩
  · exact Or.inr ⟨hv, hw⟩

end AhlbergHoffman.Strict.Improvement.ExtractionPathwiseAux
