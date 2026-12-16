/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.HEdge
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.VEdge
public import Mathlib.Data.Int.Interval

/-!
# Detour routes around a bond and square perimeters

Source: Part V, Section 2 (the four edge-disjoint routes between the ends of a bond and `W_b`, the
least of their raw
costs) and Part V, Proposition 2.3 and Section 2 (proof of `metric:proxy`: the 64 raw square
perimeters with center `u` and integer radii
`2, …, 65`, and `S_e`, the cost of the cheapest).

For the horizontal bond from `u` to `u + (1,0)` the four routes are given by their vertex sequences
relative to `u`:
the bond; the three-step paths above and below; and the coordinate segments with corners
`(0,0), (-1,0), (-1,2), (2,2), (2,0), (1,0)`. For the vertical bond from `u` to `u + (0,1)` the same
routes are rotated
by `(a, b) ↦ (-b, a)`. A *route* is a relative vertex list whose consecutive vertices are adjacent
in the grid (a
translation of such a list is again a chain of adjacent vertices), so that the cost of the route,
the sum of the edge
weights it traverses, is defined by the adjacency proofs and not by a default for non-adjacent
vertices.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-! ### Routes -/

theorem gridAdj_add_left (u a b : ℤ × ℤ) : grid.Adj (u + a) (u + b) ↔ grid.Adj a b := by
  simp only [gridAdj_iff, add_assoc, add_right_inj]

/-- The quarter-turn `(a, b) ↦ (-b, a)`, which carries the horizontal bond to the vertical one. -/
def quarterTurn (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

theorem gridAdj_quarterTurn (a b : ℤ × ℤ) : grid.Adj (quarterTurn a) (quarterTurn b) ↔ grid.Adj a b
  := by
  simp only [gridAdj_iff, quarterTurn, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- A route: a list of vertices (relative to a base point) in which consecutive vertices are
adjacent in the grid.
-/
structure Route where
  /-- The vertices, relative to the base point. -/
  vertices : List (ℤ × ℤ)
  /-- Consecutive vertices are adjacent. -/
  isChain : vertices.IsChain grid.Adj

/-- The route turned by `(a, b) ↦ (-b, a)`. -/
def Route.rotate (r : Route) : Route :=
  ⟨r.vertices.map quarterTurn,
    List.isChain_map_of_isChain quarterTurn (fun a b h => (gridAdj_quarterTurn a b).2 h) r.isChain⟩

/-- The sum of `ω` over the edges between consecutive vertices `u + vs[i]`, `u + vs[i+1]` of a chain
of adjacent
vertices. -/
def chainCost (ω : Config) (u : ℤ × ℤ) : (vs : List (ℤ × ℤ)) → vs.IsChain grid.Adj → ℝ≥0
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: vs, h =>
    ω ⟨s(u + a, u + b), (gridAdj_add_left u a b).2 h.rel⟩ + chainCost ω u (b :: vs) h.of_cons

/-- The cost of the route `r` based at `u`: the sum of `ω` over the edges between the consecutive
vertices `u + vs[i]`,
`u + vs[i+1]`. -/
def routeCost (ω : Config) (u : ℤ × ℤ) (r : Route) : ℝ≥0 :=
  chainCost ω u r.vertices r.isChain

/-! ### The four detour routes and their least cost `W_b` -/

/-- The four routes between the ends `(0,0)`, `(1,0)` of the horizontal bond, relative to its left
end: the bond, the
three-step paths above and below, and the nine-step coordinate segments with corners
`(0,0), (-1,0), (-1,2), (2,2), (2,0), (1,0)`. -/
def horizontalDetour : Fin 4 → Route :=
  ![⟨[(0, 0), (1, 0)], by simp [gridAdj_iff]⟩,
    ⟨[(0, 0), (0, 1), (1, 1), (1, 0)], by simp [gridAdj_iff]⟩,
    ⟨[(0, 0), (0, -1), (1, -1), (1, 0)], by simp [gridAdj_iff]⟩,
    ⟨[(0, 0), (-1, 0), (-1, 1), (-1, 2), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)],
      by simp [gridAdj_iff]⟩]

/-- The `i`-th detour route of a bond, relative to its base end: the horizontal routes, rotated by
`(a, b) ↦ (-b, a)`
when `vertical`. -/
def detourRoute (vertical : Bool) (i : Fin 4) : Route :=
  cond vertical (horizontalDetour i).rotate (horizontalDetour i)

/-- The four relative vertex lists of the detour routes (rotated when `vertical`). -/
def detourRoutes (vertical : Bool) : List (List (ℤ × ℤ)) :=
  List.ofFn fun i => (detourRoute vertical i).vertices

/-- `W_b` (Part V, Section 2): the least of the four route costs for the bond with base end `u`
(horizontal from `u` to `u + (1,0)`,
or vertical from `u` to `u + (0,1)` when `vertical`). -/
def detourCost (ω : Config) (u : ℤ × ℤ) (vertical : Bool) : ℝ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin 4 => routeCost ω u (detourRoute vertical i)

theorem detourRoutes_false : detourRoutes false =
    [[(0, 0), (1, 0)], [(0, 0), (0, 1), (1, 1), (1, 0)], [(0, 0), (0, -1), (1, -1), (1, 0)],
      [(0, 0), (-1, 0), (-1, 1), (-1, 2), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]] := by
  simp [detourRoutes, detourRoute, horizontalDetour, List.ofFn_succ]

theorem detourRoutes_true : detourRoutes true =
    [[(0, 0), (0, 1)], [(0, 0), (-1, 0), (-1, 1), (0, 1)], [(0, 0), (1, 0), (1, 1), (0, 1)],
      [(0, 0), (0, -1), (-1, -1), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, 2), (0, 2), (0, 1)]] :=
      by
  simp [detourRoutes, detourRoute, horizontalDetour, List.ofFn_succ, Route.rotate, quarterTurn]

theorem detourCost_le_routeCost (ω : Config) (u : ℤ × ℤ) (vertical : Bool) (i : Fin 4) :
    detourCost ω u vertical ≤ routeCost ω u (detourRoute vertical i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_routeCost_eq_detourCost (ω : Config) (u : ℤ × ℤ) (vertical : Bool) :
    ∃ i : Fin 4, detourCost ω u vertical = routeCost ω u (detourRoute vertical i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    fun i : Fin 4 => routeCost ω u (detourRoute vertical i)
  exact ⟨i, hi⟩

/-- The bond itself is one of the routes: `W_b` is at most the weight of the bond (horizontal case).
-/
theorem detourCost_le_bond (ω : Config) (u : ℤ × ℤ) : detourCost ω u false ≤ ω (hEdge u) := by
  refine (detourCost_le_routeCost ω u false 0).trans (le_of_eq ?_)
  have : (⟨s(u + (0, 0), u + (1, 0)), (gridAdj_add_left u _ _).2 (by simp [gridAdj_iff])⟩ : Edge) =
  hEdge u :=
    Subtype.ext (by simp [hEdge])
  simp [routeCost, chainCost, detourRoute, horizontalDetour, this]

/-- The bond itself is one of the routes: `W_b` is at most the weight of the bond (vertical case).
-/
theorem detourCost_le_vBond (ω : Config) (u : ℤ × ℤ) : detourCost ω u true ≤ ω (vEdge u) := by
  refine (detourCost_le_routeCost ω u true 0).trans (le_of_eq ?_)
  have : (⟨s(u + (0, 0), u + (0, 1)), (gridAdj_add_left u _ _).2 (by simp [gridAdj_iff])⟩ : Edge) =
  vEdge u :=
    Subtype.ext (by simp [vEdge])
  simp [routeCost, chainCost, detourRoute, horizontalDetour, Route.rotate, quarterTurn, this]

/-! ### Square perimeters -/

/-- The `8k` edges of the boundary of the square `u + [-k, k]²`: the horizontal edges `{(a,b),
(a+1,b)}` with
`b = u.2 ± k` and `u.1 - k ≤ a < u.1 + k`, and the vertical edges `{(a,b), (a,b+1)}` with `a =
  u.1 ± k` and
`u.2 - k ≤ b < u.2 + k`. -/
def perimeterEdges (u : ℤ × ℤ) (k : ℕ) : Finset Edge :=
  (Finset.Ico (u.1 - k) (u.1 + k)).image (fun a => hEdge (a, u.2 - k)) ∪
  (Finset.Ico (u.1 - k) (u.1 + k)).image (fun a => hEdge (a, u.2 + k)) ∪
  (Finset.Ico (u.2 - k) (u.2 + k)).image (fun b => vEdge (u.1 - k, b)) ∪
  (Finset.Ico (u.2 - k) (u.2 + k)).image (fun b => vEdge (u.1 + k, b))

/-- The raw cost of the boundary of the square `u + [-k, k]²`. -/
def perimeterCost (ω : Config) (u : ℤ × ℤ) (k : ℕ) : ℝ≥0 :=
  ∑ e ∈ perimeterEdges u k, ω e

/-- The integer radii `2, …, 65` of the 64 perimeters. -/
def perimeterRadii : Finset ℕ := Finset.Icc 2 65

theorem card_perimeterRadii : perimeterRadii.card = 64 := by decide

/-- `S_e` (Part V, Section 2): the cost of the cheapest of the 64 raw square perimeters with center
`u` and integer radii
`k = 2, …, 65`. -/
def minPerimeterCost (ω : Config) (u : ℤ × ℤ) : ℝ≥0 :=
  perimeterRadii.inf' ⟨2, by simp [perimeterRadii]⟩ fun k => perimeterCost ω u k

theorem minPerimeterCost_le (ω : Config) (u : ℤ × ℤ) {k : ℕ} (hk : k ∈ perimeterRadii) :
    minPerimeterCost ω u ≤ perimeterCost ω u k :=
  Finset.inf'_le _ hk

theorem exists_perimeterCost_eq_minPerimeterCost (ω : Config) (u : ℤ × ℤ) :
    ∃ k ∈ perimeterRadii, minPerimeterCost ω u = perimeterCost ω u k :=
  Finset.exists_mem_eq_inf' _ _

theorem hEdge_injective : Function.Injective hEdge := by
  intro x y h
  have h' := congrArg Subtype.val h
  simp only [hEdge, Sym2.eq_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h'
  ext <;> omega

theorem vEdge_injective : Function.Injective vEdge := by
  intro x y h
  have h' := congrArg Subtype.val h
  simp only [vEdge, Sym2.eq_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h'
  ext <;> omega

theorem hEdge_ne_vEdge (x y : ℤ × ℤ) : hEdge x ≠ vEdge y := by
  intro h
  have h' := congrArg Subtype.val h
  simp only [hEdge, vEdge, Sym2.eq_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h'
  omega

/-- The boundary of the square `u + [-k, k]²` has `8k` edges (also for `k = 0`, where it is empty).
-/
theorem card_perimeterEdges (u : ℤ × ℤ) (k : ℕ) : (perimeterEdges u k).card = 8 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [perimeterEdges]
  have hcard : ∀ a : ℤ, (Finset.Ico (a - k) (a + k)).card = 2 * k := fun a => by
    rw [Int.card_Ico]; omega
  have h1 : Disjoint ((Finset.Ico (u.1 - k) (u.1 + k)).image (fun a => hEdge (a, u.2 - k)))
      ((Finset.Ico (u.1 - k) (u.1 + k)).image (fun a => hEdge (a, u.2 + k))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩ ⟨a', -, h⟩
    have := congrArg Prod.snd (hEdge_injective h)
    simp at this
    omega
  have h2 : Disjoint ((Finset.Ico (u.2 - k) (u.2 + k)).image (fun b => vEdge (u.1 - k, b)))
      ((Finset.Ico (u.2 - k) (u.2 + k)).image (fun b => vEdge (u.1 + k, b))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨b, -, rfl⟩ ⟨b', -, h⟩
    have := congrArg Prod.fst (vEdge_injective h)
    simp at this
    omega
  have h3 : Disjoint
      ((Finset.Ico (u.1 - k) (u.1 + k)).image (fun a => hEdge (a, u.2 - k)) ∪
        (Finset.Ico (u.1 - k) (u.1 + k)).image (fun a => hEdge (a, u.2 + k)))
      ((Finset.Ico (u.2 - k) (u.2 + k)).image (fun b => vEdge (u.1 - k, b)) ∪
        (Finset.Ico (u.2 - k) (u.2 + k)).image (fun b => vEdge (u.1 + k, b))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_image]
    rintro _ (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) (⟨b, -, h⟩ | ⟨b, -, h⟩) <;>
      exact hEdge_ne_vEdge _ _ h.symm
  unfold perimeterEdges
  rw [Finset.union_assoc, Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint h2]
  have hA : ∀ b : ℤ, ((Finset.Ico (u.1 - k) (u.1 + k)).image (fun a => hEdge (a, b))).card = 2 * k
  :=
    fun b => by
      rw [Finset.card_image_of_injective _ (fun a a' h => by simpa using hEdge_injective h), hcard]
  have hB : ∀ a : ℤ, ((Finset.Ico (u.2 - k) (u.2 + k)).image (fun b => vEdge (a, b))).card = 2 * k
  :=
    fun a => by
      rw [Finset.card_image_of_injective _ (fun b b' h => by simpa using vEdge_injective h), hcard]
  rw [hA, hA, hB, hB]
  omega

/-! ### A route is a walk -/

theorem walkCost_cons' (ω : Config) {a b c : ℤ × ℤ} (h : grid.Adj a b) (p : grid.Walk b c) :
    walkCost ω (SimpleGraph.Walk.cons h p) = ω ⟨s(a, b), h⟩ + walkCost ω p := by
  simp [walkCost]

theorem exists_walk_chainCost (ω : Config) (u : ℤ × ℤ) : ∀ (vs : List (ℤ × ℤ)) (a b : ℤ × ℤ)
    (h : (a :: vs).IsChain grid.Adj), (a :: vs).getLast (List.cons_ne_nil _ _) = b →
    ∃ γ : grid.Walk (u + a) (u + b), γ.length = vs.length ∧ walkCost ω γ = chainCost ω u (a :: vs) h
    := by
  intro vs
  induction vs with
  | nil =>
    intro a b h hb
    have hab : a = b := hb
    subst hab
    exact ⟨SimpleGraph.Walk.nil, by simp, by simp [walkCost, chainCost]⟩
  | cons c vs ih =>
    intro a b h hb
    obtain ⟨γ, hlen, hcost⟩ := ih c b h.of_cons hb
    exact ⟨SimpleGraph.Walk.cons ((gridAdj_add_left u a c).2 h.rel) γ, by simp [hlen],
      by rw [walkCost_cons', hcost]; rfl⟩

/-- The cost of a route is the cost of the walk through its translated vertices: a route from `u +
a` to `u + b`
with `n` steps has a walk with `n` steps and the same cost. -/
theorem exists_walk_routeCost (ω : Config) (u : ℤ × ℤ) (r : Route) {a b : ℤ × ℤ} {vs : List (ℤ × ℤ)}
    (hr : r.vertices = a :: vs) (hb : (a :: vs).getLast (List.cons_ne_nil _ _) = b) :
    ∃ γ : grid.Walk (u + a) (u + b), γ.length = vs.length ∧ walkCost ω γ = routeCost ω u r := by
  obtain ⟨γ, h1, h2⟩ := exists_walk_chainCost ω u vs a b (hr ▸ r.isChain) hb
  refine ⟨γ, h1, ?_⟩
  rw [h2]
  unfold routeCost
  congr 1
  simp [hr]

/-- `W_b` (horizontal bond) is the cost of a walk from `u` to `u + (1,0)` of at most nine steps. -/
theorem exists_walk_detourCost (ω : Config) (u : ℤ × ℤ) :
    ∃ γ : grid.Walk u (u + (1, 0)), γ.length ≤ 9 ∧ walkCost ω γ = detourCost ω u false := by
  obtain ⟨i, hi⟩ := exists_routeCost_eq_detourCost ω u false
  rw [hi]
  have key : ∃ γ : grid.Walk (u + (0, 0)) (u + (1, 0)), γ.length ≤ 9 ∧
      walkCost ω γ = routeCost ω u (detourRoute false i) := by
    fin_cases i
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute false 0) (a := (0, 0)) (b := (1,
    0))
        (vs := [(1, 0)]) rfl rfl
      exact ⟨γ, by simp [h1], h2⟩
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute false 1) (a := (0, 0)) (b := (1,
    0))
        (vs := [(0, 1), (1, 1), (1, 0)]) rfl rfl
      exact ⟨γ, by simp [h1], h2⟩
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute false 2) (a := (0, 0)) (b := (1,
    0))
        (vs := [(0, -1), (1, -1), (1, 0)]) rfl rfl
      exact ⟨γ, by simp [h1], h2⟩
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute false 3) (a := (0, 0)) (b := (1,
    0))
        (vs := [(-1, 0), (-1, 1), (-1, 2), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]) rfl rfl
      exact ⟨γ, by simp [h1], h2⟩
  obtain ⟨γ, h1, h2⟩ := key
  exact ⟨γ.copy (by simp) rfl, by simpa using h1, by rw [← h2]; simp [walkCost]⟩

/-- `W_b` (vertical bond) is the cost of a walk from `u` to `u + (0,1)` of at most nine steps. -/
theorem exists_walk_detourCost_vertical (ω : Config) (u : ℤ × ℤ) :
    ∃ γ : grid.Walk u (u + (0, 1)), γ.length ≤ 9 ∧ walkCost ω γ = detourCost ω u true := by
  obtain ⟨i, hi⟩ := exists_routeCost_eq_detourCost ω u true
  rw [hi]
  have key : ∃ γ : grid.Walk (u + (0, 0)) (u + (0, 1)), γ.length ≤ 9 ∧
      walkCost ω γ = routeCost ω u (detourRoute true i) := by
    fin_cases i
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute true 0) (a := (0, 0)) (b := (0,
    1))
        (vs := [(0, 1)]) (by simp [detourRoute, horizontalDetour, Route.rotate, quarterTurn]) rfl
      exact ⟨γ, by simp [h1], h2⟩
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute true 1) (a := (0, 0)) (b := (0,
    1))
        (vs := [(-1, 0), (-1, 1), (0, 1)]) (by simp [detourRoute, horizontalDetour, Route.rotate,
        quarterTurn]) rfl
      exact ⟨γ, by simp [h1], h2⟩
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute true 2) (a := (0, 0)) (b := (0,
    1))
        (vs := [(1, 0), (1, 1), (0, 1)]) (by simp [detourRoute, horizontalDetour, Route.rotate,
        quarterTurn]) rfl
      exact ⟨γ, by simp [h1], h2⟩
    · obtain ⟨γ, h1, h2⟩ := exists_walk_routeCost ω u (detourRoute true 3) (a := (0, 0)) (b := (0,
    1))
        (vs := [(0, -1), (-1, -1), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, 2), (0, 2), (0, 1)])
        (by simp [detourRoute, horizontalDetour, Route.rotate, quarterTurn]) rfl
      exact ⟨γ, by simp [h1], h2⟩
  obtain ⟨γ, h1, h2⟩ := key
  exact ⟨γ.copy (by simp) rfl, by simpa using h1, by rw [← h2]; simp [walkCost]⟩

end AhlbergHoffman.Strict.Improvement
