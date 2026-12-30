/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Potential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Interpolation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint

/-!
# Occurrence potentials at a common point

The potential is interpolated affinely along the edge of a parametrized walk, so two occurrences
with the same
position in the plane have the same occurrence potential: a position that is a lattice point is the
endpoint of both
edges, and a position interior to an edge determines that edge and the fraction along it. The
statement is for
every vertex function with values in `[0, ∞]` and the convention `0 * ∞ = 0`.
-/

@[expose] public section

open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.WindowQuantitiesLeAuxAux

open AhlbergHoffman

/-- The affine interpolation of a vertex function between `a` and `b` at the fraction `α`. -/
noncomputable def interp (φ : ℤ × ℤ → ℝ≥0∞) (a b : ℤ × ℤ) (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - α) * φ a + ENNReal.ofReal α * φ b

theorem interp_of_eq_vertex (φ : ℤ × ℤ → ℝ≥0∞) {a b : ℤ × ℤ} (hab : grid.Adj a b) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) {z : ℤ × ℤ}
    (hz : AffineMap.lineMap (toPlane a) (toPlane b) α = toPlane z) : interp φ a b α = φ z := by
  have hne : toPlane a ≠ toPlane b := fun h => hab.ne (MetricGraph.toPlane_injective h)
  have hm : toPlane z ∈ segment ℝ (toPlane a) (toPlane b) := by
    rw [← hz]
    exact lineMap_mem_segment ℝ _ _ ⟨h0, h1.le⟩
  rcases (MetricGraph.vertex_mem_segment_iff hab).1 hm with rfl | rfl
  · have : α = 0 := (AffineMap.lineMap_eq_left_iff.1 hz).resolve_left hne
    simp [interp, this]
  · have : α = 1 := (AffineMap.lineMap_eq_right_iff.1 hz).resolve_left hne
    exact absurd this h1.ne

theorem interp_eq_of_lineMap_eq (φ : ℤ × ℤ → ℝ≥0∞) {a b c d : ℤ × ℤ} (hab : grid.Adj a b)
    (hcd : grid.Adj c d) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : AffineMap.lineMap (toPlane a) (toPlane b) α = AffineMap.lineMap (toPlane c) (toPlane d) β)
      :
    interp φ a b α = interp φ c d β := by
  by_cases h0 : AffineMap.lineMap (toPlane a) (toPlane b) α = toPlane a
  · rw [interp_of_eq_vertex φ hab hα0 hα1 h0, interp_of_eq_vertex φ hcd hβ0 hβ1 (h ▸ h0)]
  by_cases h1 : AffineMap.lineMap (toPlane a) (toPlane b) α = toPlane b
  · rw [interp_of_eq_vertex φ hab hα0 hα1 h1, interp_of_eq_vertex φ hcd hβ0 hβ1 (h ▸ h1)]
  have hr : AffineMap.lineMap (toPlane a) (toPlane b) α ∈ segment ℝ (toPlane a) (toPlane b) :=
    lineMap_mem_segment ℝ _ _ ⟨hα0, hα1.le⟩
  have hs : AffineMap.lineMap (toPlane a) (toPlane b) α ∈ segment ℝ (toPlane c) (toPlane d) := by
    rw [h]
    exact lineMap_mem_segment ℝ _ _ ⟨hβ0, hβ1.le⟩
  have he := MetricGraph.edge_eq_of_interior hab hcd hr hs h0 h1
  have hne : toPlane a ≠ toPlane b := fun h => hab.ne (MetricGraph.toPlane_injective h)
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : α = β := AffineMap.lineMap_injective ℝ hne h
    simp [interp, this]
  · have : α = 1 - β := by
      apply AffineMap.lineMap_injective ℝ hne
      rw [AffineMap.lineMap_apply_one_sub]
      exact h
    simp only [interp, this, sub_sub_cancel]
    exact add_comm _ _

/-- Two occurrences of parametrized walks at the same position have the same occurrence potential.
-/
theorem occurrencePotential_eq_of_walkPoint_eq (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config)
    (p p' : ParametrizedWalk) (u u' : ℝ) (hu : walkPoint p u = walkPoint p' u') :
    occurrencePotential h n ω p u = occurrencePotential h n ω p' u' := by
  have key := interp_eq_of_lineMap_eq (potential h n ω) (p.property.1 ⌊u⌋) (p'.property.1 ⌊u'⌋)
    (α := u - ⌊u⌋) (β := u' - ⌊u'⌋)
    (by rw [Int.self_sub_floor]; exact Int.fract_nonneg u)
    (by rw [Int.self_sub_floor]; exact Int.fract_lt_one u)
    (by rw [Int.self_sub_floor]; exact Int.fract_nonneg u')
    (by rw [Int.self_sub_floor]; exact Int.fract_lt_one u')
    (by simpa only [walkPoint, AffineMap.lineMap_apply_module] using hu)
  exact key

end AhlbergHoffman.Strict.Improvement.WindowQuantitiesLeAuxAux
