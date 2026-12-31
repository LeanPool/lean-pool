/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Cutting lattice walks at visits to a set and at the first hit of a chart radius. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corActivate_walkIn_append_iff {A : Set (Edge 1)} {u v w : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (δ : (latticeGraph 1).Walk v w) :
    corWalkIn A (γ.append δ) ↔ corWalkIn A γ ∧ corWalkIn A δ := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (by rw [Walk.darts_append]; exact List.mem_append_left _ hd),
      fun d hd => h d (by rw [Walk.darts_append]; exact List.mem_append_right _ hd)⟩
  · rintro ⟨hγ, hδ⟩
    exact hγ.append hδ

theorem corActivate_walkIn_take_drop {A : Set (Edge 1)} {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn A γ) (i : ℕ) :
    corWalkIn A (γ.take i) ∧ corWalkIn A (γ.drop i) :=
  (corActivate_walkIn_append_iff _ _).mp (by rwa [Walk.append_take_drop_eq])

theorem corActivate_mem_edge_of_walkIn {A : Set (Edge 1)} {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn A γ)
    {e : Edge 1} (he : e.val ∈ γ.edges) : e ∈ A := by
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, heq⟩ := he
  exact (Subtype.ext heq : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e) ▸ hγ d hd

theorem corActivate_support_of_walkIn {A : Set (Edge 1)} {B : Set (Vertex 1)}
    (hAB : A ⊆ corInternalEdges B) {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn A γ)
    (hu : u ∈ B) {w : Vertex 1} (hw : w ∈ γ.support) : w ∈ B := by
  by_cases hn : γ.Nil
  · cases γ with
    | nil => exact (List.mem_singleton.mp hw).symm ▸ hu
    | cons adj p => simp at hn
  · obtain ⟨e, he, hwe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hw
    exact hAB (corActivate_mem_edge_of_walkIn hγ (e := ⟨e, γ.edges_subset_edgeSet he⟩)
      he) w hwe

theorem corActivate_cost_congr {A : Set (Edge 1)} {ω ξ : Config 1}
    (he : ∀ e ∈ A, ω e = ξ e) {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn A γ) :
    walkCost ω γ = walkCost ξ γ :=
  walkCost_congr ω γ fun e he' => he e (corActivate_mem_edge_of_walkIn hγ he')

/-- The prefix includes the first visit vertex. Every dart of that prefix
starts outside the set. -/
theorem corActivate_exists_first_visit (B : Set (Vertex 1)) {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (h : ∃ z ∈ γ.support, z ∈ B) :
    ∃ z ∈ B, ∃ (α : (latticeGraph 1).Walk u z) (β : (latticeGraph 1).Walk z v),
      α.append β = γ ∧ ∀ d ∈ α.darts, d.fst ∉ B := by
  classical
  induction γ with
  | nil =>
    obtain ⟨z, hz, hzB⟩ := h
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨_, hzB, .nil, .nil, rfl, by simp⟩
  | @cons u w v a γ ih =>
    by_cases hu : u ∈ B
    · exact ⟨u, hu, .nil, .cons a γ, rfl, by simp⟩
    · have htail : ∃ z ∈ γ.support, z ∈ B := by
        obtain ⟨z, hz, hzB⟩ := h
        rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => False.elim (hu (h ▸ hzB))) (fun h => ⟨z, h, hzB⟩)
      obtain ⟨z, hz, α, β, heq, hα⟩ := ih htail
      refine ⟨z, hz, .cons a α, β, by rw [Walk.cons_append, heq], ?_⟩
      intro d hd
      rw [Walk.darts_cons, List.mem_cons] at hd
      exact hd.elim (fun he => he ▸ hu) (hα d)

theorem corActivate_exists_between_visits (B : Set (Vertex 1)) {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (h : ∃ z ∈ γ.support, z ∈ B) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ (α : (latticeGraph 1).Walk u x)
      (β : (latticeGraph 1).Walk x y) (δ : (latticeGraph 1).Walk y v),
      (α.append β).append δ = γ ∧
        (∀ d ∈ α.darts, d.fst ∉ B) ∧ (∀ d ∈ δ.reverse.darts, d.fst ∉ B) := by
  obtain ⟨x, hx, α, rest, he, hα⟩ := corActivate_exists_first_visit B γ h
  obtain ⟨y, hy, δ, β, hr, hδ⟩ :=
    corActivate_exists_first_visit B rest.reverse ⟨x, rest.reverse.end_mem_support, hx⟩
  refine ⟨x, hx, y, hy, α, β.reverse, δ.reverse, ?_, hα, ?_⟩
  · rw [← Walk.append_assoc, ← Walk.reverse_append, hr, Walk.reverse_reverse, he]
  · rwa [Walk.reverse_reverse]

theorem corActivate_walkIn_avoid {A : Set (Edge 1)} {B : Set (Vertex 1)}
    {u v : Vertex 1} {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn A γ)
    (h : ∀ d ∈ γ.darts, d.fst ∉ B) : corWalkIn (A \ corInternalEdges B) γ :=
  fun d hd => ⟨hγ d hd, fun he => h d hd (he d.fst (Sym2.mem_mk_left _ _))⟩

/-- A walk starting inside a chart radius hits its boundary before reaching
a larger radius. -/
theorem corActivate_exists_first_radius {k : ℤ} (hk : |k| ≤ 1) {p u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) {r : ℕ} (hu : corRadius k (u - p) ≤ r)
    (hv : r ≤ corRadius k (v - p)) :
    ∃ i ≤ γ.length, corRadius k (γ.getVert i - p) = r ∧
      ∀ w ∈ (γ.take i).support, w ∈ corBox k p r := by
  classical
  have hex : ∃ i, i ≤ γ.length ∧ r ≤ corRadius k (γ.getVert i - p) :=
    ⟨γ.length, le_rfl, by simpa only [Walk.getVert_length] using hv⟩
  let i := Nat.find hex
  obtain ⟨hi, hri⟩ : i ≤ γ.length ∧ r ≤ corRadius k (γ.getVert i - p) := Nat.find_spec hex
  have hprev (j : ℕ) (hj : j < i) : corRadius k (γ.getVert j - p) < r :=
    lt_of_not_ge fun h => Nat.find_min hex hj ⟨hj.le.trans hi, h⟩
  have heq : corRadius k (γ.getVert i - p) = r := by
    refine le_antisymm ?_ hri
    by_cases hz : i = 0
    · simpa only [hz, Walk.getVert_zero] using hu
    · let j := i - 1
      have hj : j + 1 = i := by dsimp [j]; omega
      have hj' : j < γ.length := by omega
      have hstep := corCoarse_radius_sub_le_add k p (γ.getVert j) (γ.getVert (j + 1))
      rw [corRadius_eq_one_of_adj hk (γ.adj_getVert_succ hj'), hj] at hstep
      have hp := hprev j (by omega)
      omega
  refine ⟨i, hi, heq, ?_⟩
  intro w hw
  obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hw
  have hji : j ≤ i := by
    rw [Walk.length_support, Walk.take_length, min_eq_left hi] at hj
    omega
  have he := (γ.take i).getVert_eq_support_getElem
    (show j ≤ (γ.take i).length by rwa [Walk.take_length, min_eq_left hi])
  rw [Walk.take_getVert, min_eq_right hji, hjw] at he
  change corRadius k (w - p) ≤ r
  rw [← he]
  rcases hji.lt_or_eq with hj' | rfl
  · exact (hprev j hj').le
  · exact heq.le

end FPPLattice
