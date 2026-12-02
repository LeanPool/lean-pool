/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Data.Finset.Sort

/-!
# Components of an induced integer graph

In the graph induced on a set of integers from the ambient integer Hasse graph,
two vertices are reachable exactly when every integer between them is in the set.
No finiteness or nonemptiness assumption on the set is required.

## Main results

* `SimpleGraph.hasse_int_induce_reachable_iff` characterizes reachability by interval
  containment.
* `SimpleGraph.ConnectedComponent.ordConnected_image_hasse_int_induce` shows that
  the coordinates of each component are order-connected.
* `SimpleGraph.ConnectedComponent.nonempty_pathGraph_iso_hasse_int_induce_finset`
  identifies each component of a finite domain with the path on its number of vertices.

This is the geometric ingredient of the reduction to connected components in the
one-dimensional area-law note of TNLean, `docs/notes/one_dimensional_note/part1_arealaw.tex`,
lines 71–80; the induced nearest-neighbor graph is specified in `part0_preamble.tex:191–199`.

Moved from TNLean, `TNLean/Algebra/IntegerHasseGraph.lean` at commit `49b78ed821` (Apache-2.0).
-/

@[expose] public section

namespace SimpleGraph

/-- An edge of the induced integer graph cannot cross a missing integer.
One-dimensional area-law note, standing graph at `part0_preamble.tex:191–199`
and component reduction at `part1_arealaw.tex:71–80`. -/
private theorem lt_iff_lt_of_hasse_int_induce_adj {S : Set ℤ} {x y : S} {z : ℤ}
    (hz : z ∉ S) (hxy : ((hasse ℤ).induce S).Adj x y) :
    (x : ℤ) < z ↔ (y : ℤ) < z := by
  have hxne : (x : ℤ) ≠ z := ne_of_mem_of_not_mem x.property hz
  have hyne : (y : ℤ) ≠ z := ne_of_mem_of_not_mem y.property hz
  have hstep : (x : ℤ) + 1 = (y : ℤ) ∨ (y : ℤ) + 1 = (x : ℤ) := by
    simpa only [induce_adj, hasse_adj, Order.covBy_iff_add_one_eq] using hxy
  omega

private theorem lt_iff_lt_of_hasse_int_induce_reachable {S : Set ℤ} {x y : S}
    {z : ℤ} (hz : z ∉ S) (hxy : ((hasse ℤ).induce S).Reachable x y) :
    (x : ℤ) < z ↔ (y : ℤ) < z := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => exact Iff.rfl
  | cons h _ ih => exact (lt_iff_lt_of_hasse_int_induce_adj hz h).trans ih

private theorem mem_of_hasse_int_induce_reachable {S : Set ℤ} {x y : S}
    (hxy : ((hasse ℤ).induce S).Reachable x y) {z : ℤ}
    (hzmin : min (x : ℤ) (y : ℤ) ≤ z) (hzmax : z ≤ max (x : ℤ) (y : ℤ)) :
    z ∈ S := by
  by_contra hz
  have hcut := lt_iff_lt_of_hasse_int_induce_reachable hz hxy
  have hxne : (x : ℤ) ≠ z := ne_of_mem_of_not_mem x.property hz
  have hyne : (y : ℤ) ≠ z := ne_of_mem_of_not_mem y.property hz
  rcases le_total (x : ℤ) (y : ℤ) with h | h
  · rw [min_eq_left h] at hzmin
    rw [max_eq_right h] at hzmax
    omega
  · rw [min_eq_right h] at hzmin
    rw [max_eq_left h] at hzmax
    omega

private theorem hasse_int_induce_reachable_of_le {S : Set ℤ} (x y : S)
    (hxy : (x : ℤ) ≤ (y : ℤ))
    (hS : ∀ z : ℤ, (x : ℤ) ≤ z → z ≤ (y : ℤ) → z ∈ S) :
    ((hasse ℤ).induce S).Reachable x y := by
  have hreach : ∀ (n : ℤ), (x : ℤ) ≤ n → n ≤ (y : ℤ) →
      ∀ hn : n ∈ S, ((hasse ℤ).induce S).Reachable x ⟨n, hn⟩ := by
    apply Int.leInduction
    · intro _ hn
      exact Reachable.refl x
    · intro n hxn ih hny hn
      have hny' : n ≤ (y : ℤ) := by omega
      have hn' : n ∈ S := hS n hxn hny'
      have hadj : ((hasse ℤ).induce S).Adj ⟨n, hn'⟩ ⟨n + 1, hn⟩ := by
        exact Or.inl (Order.covBy_iff_add_one_eq.mpr rfl)
      exact (ih hny' hn').trans hadj.reachable
  exact hreach (y : ℤ) hxy le_rfl y.property

/-- In the induced ambient integer Hasse graph, two vertices are reachable if and only if
all integers between them belong to the domain. No finiteness assumption on the domain
is required. This is the interval geometry used in the component reduction in the
one-dimensional area-law note, `part1_arealaw.tex:71–80`, for the standing graph specified in
`part0_preamble.tex:191–199`. -/
theorem hasse_int_induce_reachable_iff (S : Set ℤ) (x y : S) :
    ((hasse ℤ).induce S).Reachable x y ↔
      ∀ z : ℤ, min (x : ℤ) (y : ℤ) ≤ z →
        z ≤ max (x : ℤ) (y : ℤ) → z ∈ S := by
  constructor
  · intro hxy z hzmin hzmax
    exact mem_of_hasse_int_induce_reachable hxy hzmin hzmax
  · intro hS
    rcases le_total (x : ℤ) (y : ℤ) with hxy | hyx
    · exact hasse_int_induce_reachable_of_le x y hxy fun z hxz hzy ↦
        hS z (by simpa only [min_eq_left hxy] using hxz)
          (by simpa only [max_eq_right hxy] using hzy)
    · exact (hasse_int_induce_reachable_of_le y x hyx fun z hyz hzx ↦
        hS z (by simpa only [min_eq_right hyx] using hyz)
          (by simpa only [max_eq_left hyx] using hzx)).symm

/-- The coordinates of each connected component of an induced integer graph form an
order-connected set. This interval property is used in the component reduction in the
one-dimensional area-law note, `part1_arealaw.tex:71–80`. -/
theorem ConnectedComponent.ordConnected_image_hasse_int_induce (S : Set ℤ)
    (C : ((hasse ℤ).induce S).ConnectedComponent) :
    Set.OrdConnected (Subtype.val '' C.supp) := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z ⟨hxz, hzy⟩
  have hxy := C.reachable_of_mem_supp hx hy
  have hinterval := (hasse_int_induce_reachable_iff S x y).mp hxy
  have hz : z ∈ S := hinterval z ((min_le_left _ _).trans hxz)
    (hzy.trans (le_max_right _ _))
  have hxz' : ((hasse ℤ).induce S).Reachable x ⟨z, hz⟩ :=
    hasse_int_induce_reachable_of_le x ⟨z, hz⟩ hxz fun w hxw hwz ↦
      hinterval w ((min_le_left _ _).trans hxw)
        ((hwz.trans hzy).trans (le_max_right _ _))
  refine ⟨⟨z, hz⟩, ?_, rfl⟩
  rw [ConnectedComponent.mem_supp_iff] at hx ⊢
  exact (ConnectedComponent.sound hxz').symm.trans hx

private theorem hasse_int_component_covBy_iff (Λ : Finset ℤ)
    (C : ((hasse ℤ).induce (Λ : Set ℤ)).ConnectedComponent) (x y : C) :
    (x.val : ℤ) ⋖ (y.val : ℤ) ↔ x ⋖ y := by
  let f : C ↪o ℤ :=
    (OrderEmbedding.subtype (fun x : (Λ : Set ℤ) ↦ x ∈ C.supp)).trans
      (OrderEmbedding.subtype (fun z : ℤ ↦ z ∈ Λ))
  have hrange : Set.range f = Subtype.val '' C.supp := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hconv : Set.OrdConnected (Set.range f) := by
    rw [hrange]
    exact C.ordConnected_image_hasse_int_induce (Λ : Set ℤ)
  exact hconv.apply_covBy_apply_iff f

/-- A connected component of a finite induced integer graph is a finite path, with
its canonical cardinality as the number of vertices. No positivity or nonemptiness
assumption on the domain is needed. This is the component interval chart used in the
one-dimensional area-law note, `part1_arealaw.tex:71–80`, for the standing graph specified in
`part0_preamble.tex:191–199`. -/
theorem ConnectedComponent.nonempty_pathGraph_iso_hasse_int_induce_finset
    (Λ : Finset ℤ)
    (C : ((hasse ℤ).induce (Λ : Set ℤ)).ConnectedComponent) :
    Nonempty (pathGraph (Nat.card C) ≃g C.toSimpleGraph) := by
  classical
  let _ := Fintype.ofFinite C
  let e : Fin (Nat.card C) ≃o C :=
    Fintype.orderIsoFinOfCardEq C Nat.card_eq_fintype_card.symm
  refine ⟨{ e.toEquiv with map_rel_iff' := ?_ }⟩
  intro i j
  change ((e i).val : ℤ) ⋖ ((e j).val : ℤ) ∨
      ((e j).val : ℤ) ⋖ ((e i).val : ℤ) ↔ i ⋖ j ∨ j ⋖ i
  simp only [hasse_int_component_covBy_iff, apply_covBy_apply_iff]

end SimpleGraph
