/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

/-! # Temporal graphs, strict journeys, and minimum connectivity requirements -/

@[expose] public section

namespace TemporalMinCRS

/-- A temporal edge on the vertex set `Fin n` (`arXiv:2604.27227v1`, Definition 1, p. 5): a pair
`({u, v}, t)` of an unordered pair of endpoints and an appearance time. -/
abbrev TemporalEdge (n : ℕ) : Type := Sym2 (Fin n) × ℕ

/-- Temporal graph (Definition 1, p. 5): a finite set of distinct temporal edges `({u, v}, t)` where
`u, v` are distinct vertices and `t ∈ ℕ*`. The vertex set is `Fin n`; the set of temporal edges is
`G`, and the number of temporal edges is `G.card`. -/
def IsTemporalGraph {n : ℕ} (G : Finset (TemporalEdge n)) : Prop :=
  ∀ e ∈ G, ¬ e.1.IsDiag ∧ 0 < e.2

/-- Simple temporal graph (p. 5): "for any pair `{u, v}` there is at most one temporal edge with
endpoints `u` and `v`", i.e. no edge between the same two vertices appears at two different
times. -/
def IsSimple {n : ℕ} (G : Finset (TemporalEdge n)) : Prop :=
  ∀ e ∈ G, ∀ e' ∈ G, e.1 = e'.1 → e = e'

/-- One further step of a journey. `a = (x, t)` means: the journey is at vertex `x` and its last
temporal edge had appearance time `t`. The step uses the temporal edge `({x, y}, t')` with `t < t'`
and leads to `b = (y, t')`. -/
def JourneyStep {n : ℕ} (G : Finset (TemporalEdge n)) (a b : Fin n × ℕ) : Prop :=
  a.2 < b.2 ∧ (s(a.1, b.1), b.2) ∈ G

/-- Journeys (Definition 2, pp. 5-6): a sequence `(u_0, u_1, t_0), …, (u_{k-1}, u_k, t_{k-1})` with
every `({u_i, u_{i+1}}, t_i)` a temporal edge and `t_i < t_{i+1}` (strict journeys).
`Journey G u v t` says: there is a journey with at least one temporal edge from `u` to `v` whose
last temporal edge has appearance time `t`. It consists of a first temporal edge `({u, w}, t₀)`
followed by zero or more further steps. -/
def Journey {n : ℕ} (G : Finset (TemporalEdge n)) (u v : Fin n) (t : ℕ) : Prop :=
  ∃ (w : Fin n) (t₀ : ℕ),
    (s(u, w), t₀) ∈ G ∧ Relation.ReflTransGen (JourneyStep G) (w, t₀) (v, t)

/-- Reachability (Definition 3, p. 6): `v` is reachable from `u` if there is a journey from `u` to
`v`. For `u ≠ v` this is the arc `(u, v)` of the reachability graph `Reach(G)`. -/
def Reaches {n : ℕ} (G : Finset (TemporalEdge n)) (u v : Fin n) : Prop :=
  ∃ t : ℕ, Journey G u v t

/-- `G` satisfies the request graph `R` (problem CRS, p. 6): for every arc `(u, v)` of the digraph
`R` there is a journey from `u` to `v` in `G`. `R u v` means that `(u, v)` is an arc. Digraphs have
no loops, so only pairs `u ≠ v` are requests. -/
def Satisfies {n : ℕ} (G : Finset (TemporalEdge n)) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, u ≠ v → R u v → Reaches G u v

/-- A solution of CRS / MinCRS on the request graph `R` (pp. 6-7): a temporal graph on the same
vertex set whose reachability graph contains all arcs of `R`. Its cost is `G.card`. -/
def IsSolution {n : ℕ} (G : Finset (TemporalEdge n)) (R : Fin n → Fin n → Prop) : Prop :=
  IsTemporalGraph G ∧ Satisfies G R

/-- An optimal solution of MinCRS on `R` (p. 7): a solution with the minimum number of temporal
edges among all solutions. -/
def IsOptimalSolution {n : ℕ} (G : Finset (TemporalEdge n)) (R : Fin n → Fin n → Prop) : Prop :=
  IsSolution G R ∧ ∀ H : Finset (TemporalEdge n), IsSolution H R → G.card ≤ H.card

/-- The conjecture of Bellitto, Bouton Popper, Cauvi, Escoffier and Maistre-Matus (Section 5, last
item, p. 24): "every instance of MinCRS admits a simple optimal solution i.e. an optimal solution
where an edge between the same two vertices cannot appear at several different times". An instance
is a request graph `R` on `n` vertices. -/
def SimpleOptimalSolutionConjecture : Prop :=
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop),
    ∃ G : Finset (TemporalEdge n), IsOptimalSolution G R ∧ IsSimple G

/-- Equivalent form 2, without request graphs (`sanity_iff_reach_domination`; take
`R = Reach(G)`): every temporal graph is dominated, in reachability, by a simple temporal graph with
at most as many temporal edges. -/
def ReachDominationForm : Prop :=
  ∀ (n : ℕ) (G : Finset (TemporalEdge n)), IsTemporalGraph G →
    ∃ G' : Finset (TemporalEdge n),
      IsTemporalGraph G' ∧ IsSimple G' ∧ G'.card ≤ G.card ∧
      ∀ u v : Fin n, u ≠ v → Reaches G u v → Reaches G' u v

end TemporalMinCRS

end
