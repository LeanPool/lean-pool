/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane

/-!
# Two unit lattice edges that meet share an endpoint

Helper for `wall_crossing`. A point common to two (possibly degenerate) unit lattice edges
`[u, u']` and `[v, v']` forces an endpoint of the first to coincide with an endpoint of the second.
The proof compares the coordinate intervals of the two edges, which are integer intervals, and then
finishes by integer arithmetic over the five possible shapes of each edge.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.WallCrossingAux

/-- A convex combination of two reals lies between their minimum and maximum. -/
theorem convex_comb_bounds (x y θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    min x y ≤ (1 - θ) * x + θ * y ∧ (1 - θ) * x + θ * y ≤ max x y := by
  obtain ⟨h0, h1⟩ := hθ
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

/-- Two integer-endpoint segments with a common point have overlapping coordinate intervals. -/
theorem interval_overlap (a a' b b' : ℤ) {θ φ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hφ : φ ∈ Icc (0 : ℝ) 1) (h : (1 - θ) * a + θ * a' = (1 - φ) * b + φ * b') :
    min a a' ≤ max b b' ∧ min b b' ≤ max a a' := by
  have h1 := convex_comb_bounds (a : ℝ) a' θ hθ
  have h2 := convex_comb_bounds (b : ℝ) b' φ hφ
  rw [h] at h1
  constructor
  · have : ((min a a' : ℤ) : ℝ) ≤ ((max b b' : ℤ) : ℝ) := by
      rw [Int.cast_min, Int.cast_max]; linarith [h1.1, h2.2]
    exact_mod_cast this
  · have : ((min b b' : ℤ) : ℝ) ≤ ((max a a' : ℤ) : ℝ) := by
      rw [Int.cast_min, Int.cast_max]; linarith [h1.2, h2.1]
    exact_mod_cast this

/-- The five shapes of a possibly degenerate unit lattice edge. -/
theorem edge_cases {u u' : ℤ × ℤ} (h : u = u' ∨ grid.Adj u u') :
    (u.1 = u'.1 ∧ u.2 = u'.2) ∨ (u'.1 = u.1 + 1 ∧ u'.2 = u.2) ∨ (u'.1 = u.1 ∧ u'.2 = u.2 + 1) ∨
      (u.1 = u'.1 + 1 ∧ u.2 = u'.2) ∨ (u.1 = u'.1 ∧ u.2 = u'.2 + 1) := by
  rcases h with rfl | h
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    · rcases h with h | h
      · exact Or.inr (Or.inl (by simp [h]))
      · exact Or.inr (Or.inr (Or.inl (by simp [h])))
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [h]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [h]))))

/-- The integer core of `shared_vertex`, after splitting each edge into its five shapes. -/
theorem shared_int (u1 u2 u1' u2' v1 v2 v1' v2' : ℤ)
    (hu : (u1 = u1' ∧ u2 = u2') ∨ (u1' = u1 + 1 ∧ u2' = u2) ∨ (u1' = u1 ∧ u2' = u2 + 1) ∨
      (u1 = u1' + 1 ∧ u2 = u2') ∨ (u1 = u1' ∧ u2 = u2' + 1))
    (hv : (v1 = v1' ∧ v2 = v2') ∨ (v1' = v1 + 1 ∧ v2' = v2) ∨ (v1' = v1 ∧ v2' = v2 + 1) ∨
      (v1 = v1' + 1 ∧ v2 = v2') ∨ (v1 = v1' ∧ v2 = v2' + 1))
    (a0 : min u1 u1' ≤ max v1 v1') (a1 : min v1 v1' ≤ max u1 u1')
    (b0 : min u2 u2' ≤ max v2 v2') (b1 : min v2 v2' ≤ max u2 u2') :
    (u1 = v1 ∧ u2 = v2) ∨ (u1 = v1' ∧ u2 = v2') ∨ (u1' = v1 ∧ u2' = v2) ∨
      (u1' = v1' ∧ u2' = v2') := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  omega

/-- Two unit lattice edges that share a point share an endpoint. -/
theorem shared_vertex {u u' v v' : ℤ × ℤ} (hu : u = u' ∨ grid.Adj u u')
    (hv : v = v' ∨ grid.Adj v v') {θ φ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hφ : φ ∈ Icc (0 : ℝ) 1)
    (h : (1 - θ) • toPlane u + θ • toPlane u' = (1 - φ) • toPlane v + φ • toPlane v') :
    u = v ∨ u = v' ∨ u' = v ∨ u' = v' := by
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp only [toPlane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  obtain ⟨a0, a1⟩ := interval_overlap u.1 u'.1 v.1 v'.1 hθ hφ h0
  obtain ⟨b0, b1⟩ := interval_overlap u.2 u'.2 v.2 v'.2 hθ hφ h1
  have := shared_int u.1 u.2 u'.1 u'.2 v.1 v.2 v'.1 v'.2 (edge_cases hu) (edge_cases hv)
    a0 a1 b0 b1
  simpa only [Prod.ext_iff] using this

end AhlbergHoffman.Strict.Improvement.WallCrossingAux
