/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint

/-!
# Lattice edges that meet share an endpoint (helper for `commonVertex_of_commonPoint`)

Two edges of `ℤ²`, viewed as segments of the plane, that contain a common point share an endpoint
(`exists_common_vertex`). Every endpoint of an edge containing `x` lies within the lattice constant
`K_lat = latticeConstant g` of `x` in the oblique norm (`vertex_norm_le`). The point `walkPoint p u`
lies on
the edge of `p` between the vertex occurrences `⌊u⌋` and `⌊u⌋ + 1` (`walkPoint_mem_segment`).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

open AhlbergHoffman

/-- Integer form of the claim: unit edges of `ℤ²` whose coordinate ranges overlap share an endpoint.
-/
theorem edge_overlap_int {a b c d : ℤ × ℤ} (hab : grid.Adj a b) (hcd : grid.Adj c d)
    (h1 : min a.1 b.1 ≤ max c.1 d.1) (h1' : min c.1 d.1 ≤ max a.1 b.1)
    (h2 : min a.2 b.2 ≤ max c.2 d.2) (h2' : min c.2 d.2 ≤ max a.2 b.2) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [grid, SimpleGraph.fromRel_adj, Prod.ext_iff, Prod.fst_add, Prod.snd_add, ne_eq]
    at hab hcd ⊢
  obtain ⟨-, hab⟩ := hab
  obtain ⟨-, hcd⟩ := hcd
  rcases hab with (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) <;>
  rcases hcd with (⟨k, k'⟩ | ⟨k, k'⟩) | (⟨k, k'⟩ | ⟨k, k'⟩) <;> omega

/-- A point of a segment between two lattice points has each coordinate between those of the
endpoints. -/
theorem coord_mem_uIcc {a b : ℤ × ℤ} {x : Plane} (hx : x ∈ segment ℝ (toPlane a) (toPlane b))
    (i : Fin 2) : x i ∈ Set.uIcc (toPlane a i) (toPlane b i) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have := (convex_uIcc (toPlane a i) (toPlane b i)) Set.left_mem_uIcc Set.right_mem_uIcc hs ht hst
  simpa using this

/-- Two lattice edges whose segments share a point share an endpoint. -/
theorem exists_common_vertex {a b c d : ℤ × ℤ} {x : Plane} (hab : grid.Adj a b) (hcd : grid.Adj c d)
    (hx : x ∈ segment ℝ (toPlane a) (toPlane b)) (hx' : x ∈ segment ℝ (toPlane c) (toPlane d)) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  have key : ∀ (i : Fin 2) (a b c d : ℤ), x i ∈ Set.uIcc (a : ℝ) b → x i ∈ Set.uIcc (c : ℝ) d →
      min a b ≤ max c d ∧ min c d ≤ max a b := by
    intro i a b c d h h'
    rw [Set.mem_uIcc] at h h'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    · have e1 := Int.cast_le.mp (h1.trans h4)
      have e2 := Int.cast_le.mp (h3.trans h2)
      omega
  obtain ⟨h1, h1'⟩ := key 0 a.1 b.1 c.1 d.1 (by simpa [toPlane] using coord_mem_uIcc hx 0)
    (by simpa [toPlane] using coord_mem_uIcc hx' 0)
  obtain ⟨h2, h2'⟩ := key 1 a.2 b.2 c.2 d.2 (by simpa [toPlane] using coord_mem_uIcc hx 1)
    (by simpa [toPlane] using coord_mem_uIcc hx' 1)
  exact edge_overlap_int hab hcd h1 h1' h2 h2'

/-- `toPlane` is additive. -/
theorem toPlane_add (a b : ℤ × ℤ) : toPlane (a + b) = toPlane a + toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The oblique length of a lattice edge is at most the lattice constant. -/
theorem edge_norm_le (g : RoadGeometry f) {a b : ℤ × ℤ} (h : grid.Adj a b) :
    ‖g.frame (toPlane b - toPlane a)‖ ≤ latticeConstant g := by
  have h0 : ‖g.frame (toPlane (1, 0))‖ ≤ latticeConstant g := le_max_left _ _
  have h1 : ‖g.frame (toPlane (0, 1))‖ ≤ latticeConstant g := le_max_right _ _
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h⟩ := h
  rcases h with (rfl | rfl) | (rfl | rfl)
  · simpa [toPlane_add] using h0
  · simpa [toPlane_add] using h1
  · simpa [toPlane_add] using h0
  · simpa [toPlane_add] using h1

/-- Every endpoint of a lattice edge containing `x` is within the lattice constant of `x`. -/
theorem vertex_norm_le (g : RoadGeometry f) {a b : ℤ × ℤ} (h : grid.Adj a b) {x : Plane}
    (hx : x ∈ segment ℝ (toPlane a) (toPlane b)) {v : ℤ × ℤ} (hv : v = a ∨ v = b) :
    ‖g.frame (toPlane v - x)‖ ≤ latticeConstant g := by
  rw [segment_eq_image'] at hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
  have hn := edge_norm_le g h
  have hnn : 0 ≤ ‖g.frame (toPlane b - toPlane a)‖ := norm_nonneg _
  rcases hv with rfl | rfl
  · have : toPlane v - (toPlane v + θ • (toPlane b - toPlane v)) =
        -(θ • (toPlane b - toPlane v)) := by abel
    rw [this, map_neg, map_smul, norm_neg, norm_smul, Real.norm_of_nonneg hθ0]
    nlinarith
  · have : toPlane v - (toPlane a + θ • (toPlane v - toPlane a)) =
        (1 - θ) • (toPlane v - toPlane a) := by module
    rw [this, map_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith

/-- The point `walkPoint p u` lies on the edge of `p` between the vertex occurrences `⌊u⌋` and `⌊u⌋
+ 1`.
-/
theorem walkPoint_mem_segment (p : ParametrizedWalk) (u : ℝ) :
    walkPoint p u ∈ segment ℝ (toPlane (p.val.1 ⌊u⌋)) (toPlane (p.val.1 (⌊u⌋ + 1))) := by
  refine ⟨1 - (u - ⌊u⌋), u - ⌊u⌋, ?_, ?_, by ring, rfl⟩
  · rw [Int.self_sub_floor]; linarith [Int.fract_lt_one u]
  · rw [Int.self_sub_floor]; exact Int.fract_nonneg u

/-- At an integer occurrence the walk is at the corresponding vertex. -/
theorem walkPoint_intCast (p : ParametrizedWalk) (k : ℤ) :
    walkPoint p (k : ℝ) = toPlane (p.val.1 k) := by
  simp [walkPoint]

end AhlbergHoffman.Strict.Improvement
