/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Connections
public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedOpenStep
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice

/-!
# Oriented walks on the planar lattice

The level increases by one at every oriented step. A walk therefore meets every
intermediate level, and the origins of its darts stay in the cone of its starting vertex.

The graph and its walk type come from ordinary bond percolation. The predicate
`IsOrientedWalk` restricts the direction in which each edge is crossed, while
`IsOpenIn` records openness of the underlying unordered edges. The pinned
planar draft specifies the two positive coordinate steps at pl:115–125.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- `y` is one oriented step from `x`: `y = x + e₁` or `y = x + e₂`. -/
@[expose] def IsOrientedStep (x y : Vertex 1) : Prop :=
  y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1)

/-- The level `x₁ + x₂` of a vertex of `ℤ²`. -/
@[expose] def level (x : Vertex 1) : ℤ := x.1 + x.2 0

/-- A walk is oriented when each of its darts is an oriented step. -/
@[expose] def IsOrientedWalk {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) : Prop :=
  ∀ d ∈ γ.darts, IsOrientedStep d.fst d.snd

/-- `x` is joined to `y` by an oriented walk whose edges lie in `A` and are open in `ω`. -/
@[expose] def OrientedConnected (ω : Edge 1 → Bool) (A : Set (Sym2 (Vertex 1)))
    (x y : Vertex 1) : Prop :=
  ∃ γ : (latticeGraph 1).Walk x y, IsOrientedWalk γ ∧ IsOpenIn ω A γ

/-- The oriented arm event: `x` reaches the level `level x + n` by an open oriented walk. -/
@[expose] def orientedArm (x : Vertex 1) (n : ℕ) : Set (Edge 1 → Bool) :=
  {ω | ∃ y, level y = level x + n ∧ OrientedConnected ω Set.univ x y}

/-- The vertices `x + (a, b)`, `a, b ≥ 0`, `a + b < n`: the oriented cone of `x` below level
`level x + n`. -/
@[expose] def orientedCone (x : Vertex 1) (n : ℕ) : Finset (Vertex 1) :=
  ((Finset.range n ×ˢ Finset.range n).filter fun ab => ab.1 + ab.2 < n).image
    fun ab => (x.1 + ab.1, x.2 + fun _ => (ab.2 : ℤ))

/-- The edges with an endpoint in the oriented cone. -/
@[expose] def coneEdges (x : Vertex 1) (n : ℕ) : Set (Sym2 (Vertex 1)) :=
  {e | ∃ z ∈ e, z ∈ orientedCone x n}

/-! ## Direction and level -/

/-- Each positive coordinate step follows a nearest-neighbor lattice edge. -/
theorem isOrientedStep_adj {x y : Vertex 1} (h : IsOrientedStep x y) :
    (latticeGraph 1).Adj x y := by
  apply latticeGraph_adj_iff.2
  rcases h with rfl | rfl
  · exact ⟨none, true, by simp [unitStep, Prod.ext_iff]⟩
  · refine ⟨some 0, true, Prod.ext (by simp [unitStep]) ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [unitStep]

/-- Each of the two allowed steps increases the coordinate sum by exactly one. -/
theorem level_of_isOrientedStep {x y : Vertex 1} (h : IsOrientedStep x y) :
    level y = level x + 1 := by
  rcases h with rfl | rfl
  · change x.1 + 1 + x.2 0 = x.1 + x.2 0 + 1
    omega
  · change x.1 + (x.2 0 + 1) = x.1 + x.2 0 + 1
    omega

private theorem orientedWalk_cons_iff {x y z : Vertex 1} {h : (latticeGraph 1).Adj x y}
    {γ : (latticeGraph 1).Walk y z} :
    IsOrientedWalk (.cons h γ) ↔ IsOrientedStep x y ∧ IsOrientedWalk γ := by
  simp only [IsOrientedWalk, SimpleGraph.Walk.darts_cons, List.forall_mem_cons]

/-- The level difference of an oriented walk is its length. -/
theorem IsOrientedWalk.level_eq {x y : Vertex 1} {γ : (latticeGraph 1).Walk x y}
    (hγ : IsOrientedWalk γ) : level y = level x + γ.length := by
  induction γ with
  | nil => simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, add_zero]
  | cons _ γ ih =>
    obtain ⟨hs, ht⟩ := orientedWalk_cons_iff.1 hγ
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, ih ht,
      level_of_isOrientedStep hs]
    omega

/-!
## Vertices and edges in the cone

Both coordinates increase weakly along the walk. Writing an endpoint as the
starting vertex plus these two nonnegative coordinate differences identifies
the pair in the finset defining the cone. The strict bound on the level gives
a strict bound on the sum of those differences.
-/

private theorem orientedStep_coords_le {x y : Vertex 1} (h : IsOrientedStep x y) :
    x.1 ≤ y.1 ∧ x.2 0 ≤ y.2 0 := by
  rcases h with rfl | rfl
  · exact ⟨by change x.1 ≤ x.1 + 1; omega, le_rfl⟩
  · exact ⟨le_rfl, by change x.2 0 ≤ x.2 0 + 1; omega⟩

private theorem orientedWalk_coords_le {x y : Vertex 1} {γ : (latticeGraph 1).Walk x y}
    (hγ : IsOrientedWalk γ) : x.1 ≤ y.1 ∧ x.2 0 ≤ y.2 0 := by
  induction γ with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons _ _ ih =>
    obtain ⟨hs, ht⟩ := orientedWalk_cons_iff.1 hγ
    exact ⟨(orientedStep_coords_le hs).1.trans (ih ht).1,
      (orientedStep_coords_le hs).2.trans (ih ht).2⟩

private theorem oriented_mem_cone {x y : Vertex 1} {n : ℕ} (h₁ : x.1 ≤ y.1)
    (h₂ : x.2 0 ≤ y.2 0) (hl : level y < level x + n) : y ∈ orientedCone x n := by
  let a := (y.1 - x.1).toNat
  let b := (y.2 0 - x.2 0).toNat
  have ha : (a : ℤ) = y.1 - x.1 := Int.toNat_of_nonneg (sub_nonneg.mpr h₁)
  have hb : (b : ℤ) = y.2 0 - x.2 0 := Int.toNat_of_nonneg (sub_nonneg.mpr h₂)
  have hab : a + b < n := by
    unfold level at hl
    omega
  apply Finset.mem_image.2
  refine ⟨(a, b), ?_, ?_⟩
  · apply Finset.mem_filter.2
    refine ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hab⟩
    · exact Finset.mem_range.2 (by omega)
    · exact Finset.mem_range.2 (by omega)
  · apply Prod.ext
    · change x.1 + (a : ℤ) = y.1
      omega
    · funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change x.2 0 + (b : ℤ) = y.2 0
      omega

/-- An endpoint reached below the specified level belongs to the starting cone. -/
theorem oriented_mem_cone_of_walk {x y : Vertex 1} {n : ℕ} {γ : (latticeGraph 1).Walk x y}
    (hγ : IsOrientedWalk γ) (hl : level y < level x + n) : y ∈ orientedCone x n :=
  oriented_mem_cone (orientedWalk_coords_le hγ).1 (orientedWalk_coords_le hγ).2 hl

/-- A dart starts weakly northeast of the initial vertex and strictly below the final level. -/
private theorem oriented_dart_bounds {x y : Vertex 1} {γ : (latticeGraph 1).Walk x y}
    (hγ : IsOrientedWalk γ) {d : (latticeGraph 1).Dart} (hd : d ∈ γ.darts) :
    x.1 ≤ d.fst.1 ∧ x.2 0 ≤ d.fst.2 0 ∧ level d.fst < level y := by
  induction γ with
  | nil => simp at hd
  | @cons a b c h γ ih =>
    obtain ⟨hs, ht⟩ := orientedWalk_cons_iff.1 hγ
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · refine ⟨le_rfl, le_rfl, ?_⟩
      have hstep := level_of_isOrientedStep hs
      have htail := ht.level_eq
      change level a < level c
      omega
    · obtain ⟨h₁, h₂, hl⟩ := ih ht hd
      exact ⟨(orientedStep_coords_le hs).1.trans h₁, (orientedStep_coords_le hs).2.trans h₂, hl⟩

/-- Every dart of an oriented walk to level `level x + n` starts in its cone. -/
theorem oriented_dart_edge_mem_coneEdges {x y : Vertex 1} {n : ℕ}
    {γ : (latticeGraph 1).Walk x y} (hγ : IsOrientedWalk γ) (hy : level y = level x + n)
    {d : (latticeGraph 1).Dart} (hd : d ∈ γ.darts) : d.edge ∈ coneEdges x n := by
  obtain ⟨h₁, h₂, hl⟩ := oriented_dart_bounds hγ hd
  exact ⟨d.fst, Sym2.mem_mk_left _ _, oriented_mem_cone h₁ h₂ (hy ▸ hl)⟩

/-! ## Prefixes and the set of open edges -/

/-- An open oriented walk of length at least `n` has an open oriented prefix of length `n`. -/
theorem oriented_prefix {ω : Edge 1 → Bool} {A : Set (Sym2 (Vertex 1))} {x y : Vertex 1}
    {γ : (latticeGraph 1).Walk x y} (hγ : IsOrientedWalk γ) (hω : IsOpenIn ω A γ)
    {n : ℕ} (hn : n ≤ γ.length) :
    ∃ (z : Vertex 1) (q : (latticeGraph 1).Walk x z), IsOrientedWalk q ∧ IsOpenIn ω A q ∧ q.length =
    n := by
  induction γ generalizing n with
  | nil =>
    have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact ⟨_, .nil, fun _ hd => False.elim (List.not_mem_nil hd), isOpenIn_nil, rfl⟩
  | cons h γ ih =>
    cases n with
    | zero =>
      exact ⟨_, .nil, fun _ hd => False.elim (List.not_mem_nil hd), isOpenIn_nil, rfl⟩
    | succ n =>
      obtain ⟨hs, ht⟩ := orientedWalk_cons_iff.1 hγ
      obtain ⟨he, htail⟩ := isOpenIn_cons.1 hω
      obtain ⟨z, q, hq, hqo, hlen⟩ := ih ht htail (Nat.le_of_succ_le_succ hn)
      exact ⟨z, .cons h q, orientedWalk_cons_iff.2 ⟨hs, hq⟩,
        isOpenIn_cons.2 ⟨he, hqo⟩, congrArg Nat.succ hlen⟩

/-- The open-edge test on the set carrier agrees with the Boolean coordinate for the step. -/
private theorem orientedOpenStep_openSet_iff (ω : Edge 1 → Bool) {x y : Vertex 1}
    (h : (latticeGraph 1).Adj x y) :
    orientedOpenStep (openSet ω) x y ↔ IsOrientedStep x y ∧ ω ⟨s(x, y), h⟩ = true := by
  change IsOrientedStep x y ∧ (CurvatureVariance.openGraph 1 (openSet ω)).Adj x y ↔ _
  rw [CurvatureVariance.openGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hs, ⟨e, he, heq⟩, _⟩
    have he' : e = ⟨s(x, y), h⟩ := Subtype.ext heq
    exact ⟨hs, he' ▸ he⟩
  · rintro ⟨hs, hω⟩
    exact ⟨hs, ⟨⟨s(x, y), h⟩, hω, rfl⟩, (latticeGraph 1).ne_of_adj h⟩

/-- Reachability by the frozen open-step relation is equivalent to an open oriented walk.
The forward implication prepends the first step, preserving both the direction and the
open-edge test. The reverse implication reads the same data off the head of the walk. -/
theorem reflTransGen_orientedOpenStep_iff (ω : Edge 1 → Bool) (x y : Vertex 1) :
    Relation.ReflTransGen (orientedOpenStep (openSet ω)) x y ↔
      OrientedConnected ω Set.univ x y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil, fun _ hd => False.elim (List.not_mem_nil hd), isOpenIn_nil⟩
    | head hs _ ih =>
      obtain ⟨γ, hγ, hω⟩ := ih
      have ha := isOrientedStep_adj hs.1
      obtain ⟨ho, he⟩ := (orientedOpenStep_openSet_iff ω ha).1 hs
      exact ⟨.cons ha γ, orientedWalk_cons_iff.2 ⟨ho, hγ⟩,
        isOpenIn_cons.2 ⟨⟨Set.mem_univ _, he⟩, hω⟩⟩
  · rintro ⟨γ, hγ, hω⟩
    induction γ with
    | nil => exact .refl
    | cons h _ ih =>
      obtain ⟨hs, ht⟩ := orientedWalk_cons_iff.1 hγ
      exact (ih ht (isOpenIn_cons.1 hω).2).head
        ((orientedOpenStep_openSet_iff ω h).2 ⟨hs, (isOpenIn_cons.1 hω).1.2⟩)

end FPPCurvature.Oriented

end
