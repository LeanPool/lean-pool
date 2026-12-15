/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Helpers for `ring_arc`: a path along the square ring

Source: Part V, Section 2. The edges of `perimeterEdges u r` form a graph `ringGraph u r` on `ℤ²`.
Every vertex at
`ℓ^∞` distance `r` from `u` is joined to the corner `(u.1 - r, u.2 - r)` inside this graph (along
the sides), so two such
vertices are joined by a path of `ringGraph u r`. A path is a trail, so its edges are distinct and
lie in
`perimeterEdges u r`: its length is at most `8 r` and its cost at most `perimeterCost ω u r`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- A trail whose edges lie in a finite set `E` of edges has at most `|E|` steps and costs at most
`∑_{e ∈ E} ω e`.
-/
theorem trail_length_cost_le {p q : ℤ × ℤ} (A : grid.Walk p q) (hA : A.IsTrail) (E : Finset Edge)
    (hE : ∀ t ∈ A.darts, (⟨t.edge, t.edge_mem⟩ : Edge) ∈ E) :
    A.length ≤ E.card ∧ ∀ ω : Config, walkCost ω A ≤ ∑ e ∈ E, ω e := by
  classical
  set l : List Edge := A.darts.map fun t => (⟨t.edge, t.edge_mem⟩ : Edge) with hl
  have hnd : l.Nodup := by
    have h1 : l.map Subtype.val = A.edges := by
      simp [hl, SimpleGraph.Walk.edges, List.map_map, Function.comp_def]
    exact List.Nodup.of_map _ (h1 ▸ hA.edges_nodup)
  have hsub : l.toFinset ⊆ E := by
    intro e he
    simp only [List.mem_toFinset, hl, List.mem_map] at he
    obtain ⟨t, ht, rfl⟩ := he
    exact hE t ht
  refine ⟨?_, fun ω => ?_⟩
  · calc A.length = l.length := by simp [hl, SimpleGraph.Walk.length_darts]
      _ = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ E.card := Finset.card_le_card hsub
  · calc walkCost ω A = (l.map ω).sum := by simp [walkCost, hl, List.map_map, Function.comp_def]
      _ = ∑ e ∈ l.toFinset, ω e := (List.sum_toFinset _ hnd).symm
      _ ≤ ∑ e ∈ E, ω e := Finset.sum_le_sum_of_subset hsub

/-- The graph on `ℤ²` whose edges are the edges of the square perimeter `perimeterEdges u r`. -/
def ringGraph (u : ℤ × ℤ) (r : ℕ) : SimpleGraph (ℤ × ℤ) where
  Adj a b := ∃ h : grid.Adj a b, (⟨s(a, b), h⟩ : Edge) ∈ perimeterEdges u r
  symm := ⟨by
    rintro a b ⟨h, hmem⟩
    refine ⟨h.symm, ?_⟩
    have : (⟨s(b, a), h.symm⟩ : Edge) = ⟨s(a, b), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [this]⟩
  loopless := ⟨fun a ⟨h, _⟩ => grid.loopless.irrefl a h⟩

theorem ringGraph_le (u : ℤ × ℤ) (r : ℕ) : ringGraph u r ≤ grid := fun _ _ h => h.1

section Sides

variable (u : ℤ × ℤ) (r : ℕ)

theorem ringGraph_adj_h {a b : ℤ} (hb : b = u.2 - r ∨ b = u.2 + r) (ha : u.1 - r ≤ a) (ha' : a <
  u.1 + r) :
    (ringGraph u r).Adj (a, b) (a + 1, b) := by
  have hadj : grid.Adj (a, b) (a + 1, b) := by
    rw [gridAdj_iff]; left; ext <;> simp
  refine ⟨hadj, ?_⟩
  have : (⟨s((a, b), (a + 1, b)), hadj⟩ : Edge) = hEdge (a, b) :=
    Subtype.ext (by simp [hEdge])
  rw [this]
  unfold perimeterEdges
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
  rcases hb with rfl | rfl
  · exact Or.inl (Or.inl (Or.inl ⟨a, ⟨ha, ha'⟩, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨a, ⟨ha, ha'⟩, rfl⟩))

theorem ringGraph_adj_v {a b : ℤ} (ha : a = u.1 - r ∨ a = u.1 + r) (hb : u.2 - r ≤ b) (hb' : b <
  u.2 + r) :
    (ringGraph u r).Adj (a, b) (a, b + 1) := by
  have hadj : grid.Adj (a, b) (a, b + 1) := by
    rw [gridAdj_iff]; right; left; ext <;> simp
  refine ⟨hadj, ?_⟩
  have : (⟨s((a, b), (a, b + 1)), hadj⟩ : Edge) = vEdge (a, b) :=
    Subtype.ext (by simp [vEdge])
  rw [this]
  unfold perimeterEdges
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
  rcases ha with rfl | rfl
  · exact Or.inl (Or.inr ⟨b, ⟨hb, hb'⟩, rfl⟩)
  · exact Or.inr ⟨b, ⟨hb, hb'⟩, rfl⟩

theorem ringGraph_reach_h {b : ℤ} (hb : b = u.2 - r ∨ b = u.2 + r) {x y : ℤ} (hx : u.1 - r ≤
  x) (hxy : x ≤ y)
    (hy : y ≤ u.1 + r) : (ringGraph u r).Reachable (x, b) (y, b) := by
  induction y, hxy using Int.leInduction with
  | base => exact SimpleGraph.Reachable.refl _
  | succ n hn ih =>
    exact (ih (by omega)).trans (ringGraph_adj_h u r hb (by omega) (by omega)).reachable

theorem ringGraph_reach_v {a : ℤ} (ha : a = u.1 - r ∨ a = u.1 + r) {x y : ℤ} (hx : u.2 - r ≤
  x) (hxy : x ≤ y)
    (hy : y ≤ u.2 + r) : (ringGraph u r).Reachable (a, x) (a, y) := by
  induction y, hxy using Int.leInduction with
  | base => exact SimpleGraph.Reachable.refl _
  | succ n hn ih =>
    exact (ih (by omega)).trans (ringGraph_adj_v u r ha (by omega) (by omega)).reachable

/-- Every vertex at `ℓ^∞` distance `r` from `u` is joined to the corner `(u.1 - r, u.2 - r)` inside
the ring.
-/
theorem ringGraph_reachable_corner {p : ℤ × ℤ} (hp : max |p.1 - u.1| |p.2 - u.2| = (r : ℤ)) :
    (ringGraph u r).Reachable p (u.1 - r, u.2 - r) := by
  obtain ⟨x, y⟩ := p
  simp only at hp
  have hx : |x - u.1| ≤ (r : ℤ) := hp ▸ le_max_left _ _
  have hy : |y - u.2| ≤ (r : ℤ) := hp ▸ le_max_right _ _
  have hor : |x - u.1| = (r : ℤ) ∨ |y - u.2| = (r : ℤ) := by
    rcases max_choice |x - u.1| |y - u.2| with h | h
    · exact Or.inl (h ▸ hp)
    · exact Or.inr (h ▸ hp)
  rw [abs_le] at hx hy
  have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hcases : y = u.2 - r ∨ y = u.2 + r ∨ x = u.1 - r ∨ x = u.1 + r := by
    rcases hor with h | h <;> rw [abs_eq hr] at h <;> omega
  rcases hcases with h | h | h | h
  · subst h
    exact (ringGraph_reach_h u r (b := u.2 - r) (Or.inl rfl) (x := u.1 - r) (y := x)
      (by omega) (by omega) (by omega)).symm
  · subst h
    exact (ringGraph_reach_h u r (b := u.2 + r) (Or.inr rfl) (x := u.1 - r) (y := x)
      (by omega) (by omega) (by omega)).symm.trans
      (ringGraph_reach_v u r (a := u.1 - r) (Or.inl rfl) (x := u.2 - r) (y := u.2 + r)
        (by omega) (by omega) (by omega)).symm
  · subst h
    exact (ringGraph_reach_v u r (a := u.1 - r) (Or.inl rfl) (x := u.2 - r) (y := y)
      (by omega) (by omega) (by omega)).symm
  · subst h
    exact (ringGraph_reach_v u r (a := u.1 + r) (Or.inr rfl) (x := u.2 - r) (y := y)
      (by omega) (by omega) (by omega)).symm.trans
      (ringGraph_reach_h u r (b := u.2 - r) (Or.inl rfl) (x := u.1 - r) (y := u.1 + r)
        (by omega) (by omega) (by omega)).symm

/-- Two vertices at `ℓ^∞` distance `r` from `u` are joined by a path of `ringGraph u r`. -/
theorem ringGraph_reachable {p q : ℤ × ℤ} (hp : max |p.1 - u.1| |p.2 - u.2| = (r : ℤ))
    (hq : max |q.1 - u.1| |q.2 - u.2| = (r : ℤ)) : (ringGraph u r).Reachable p q :=
  (ringGraph_reachable_corner u r hp).trans (ringGraph_reachable_corner u r hq).symm

/-- The perimeter arc: two vertices of the square ring are joined by a walk of at most `8 r` steps
whose cost, in every
configuration, is at most the cost of the whole perimeter. -/
theorem exists_ring_arc {p q : ℤ × ℤ} (hp : max |p.1 - u.1| |p.2 - u.2| = (r : ℤ))
    (hq : max |q.1 - u.1| |q.2 - u.2| = (r : ℤ)) :
    ∃ A : grid.Walk p q, A.length ≤ 8 * r ∧ ∀ ω : Config, walkCost ω A ≤ perimeterCost ω u r := by
  obtain ⟨W, hW⟩ := (ringGraph_reachable u r hp hq).exists_isPath
  have hA : (W.mapLe (ringGraph_le u r)).IsTrail := (hW.mapLe (ringGraph_le u r)).isTrail
  obtain ⟨hlen, hcost⟩ :=
    trail_length_cost_le (W.mapLe (ringGraph_le u r)) hA (perimeterEdges u r) (by
    intro t ht
    have h0 : t.edge ∈ (W.mapLe (ringGraph_le u r)).edges := List.mem_map_of_mem ht
    have h1 : t.edge ∈ W.edges := by
      rwa [SimpleGraph.Walk.edges_mapLe_eq_edges] at h0
    have h2 : (ringGraph u r).Adj t.fst t.snd := (SimpleGraph.mem_edgeSet _).1
      (W.edges_subset_edgeSet h1)
    obtain ⟨h, hmem⟩ := h2
    exact hmem)
  exact ⟨W.mapLe (ringGraph_le u r), by rwa [card_perimeterEdges] at hlen, hcost⟩

end Sides

end AhlbergHoffman.Strict.Improvement
