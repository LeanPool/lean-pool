/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeRepresentationLaw

/-! Least-row representatives for DOV Definition D:bridge-rep. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeRepresentativeAssignment

open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeComponents
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open scoped NNReal

noncomputable section

/-- Walks in the observation graph are reversible, by `adjacency_symm`
(DOV Definition D:bridge-graph). -/
theorem walk_symm {n ℓ : ℕ} (δ : ℝ) (x : Fin n → Fin (ℓ + 1) → ℝ)
    {u v : Vertex n ℓ} (h : Walk δ x u v) : Walk δ x v u := by
  -- Lift adjacency symmetry to the reflexive-transitive closure.
  let r := fun p q : Vertex n ℓ => adjacency δ x p q = true
  let _ : Std.Symm r := ⟨fun p q hpq => by
    change adjacency δ x q p = true
    rw [adjacency_symm]
    exact hpq⟩
  exact (Relation.ReflTransGen.stdSymm (r := r)).symm _ _ h

/-- Every vertex belongs to its own component row set, by `Walk`
(DOV Definition D:bridge-graph). -/
theorem componentRows_nonempty {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) : (componentRows a v).Nonempty := by
  -- The reflexive walk supplies the vertex's own row.
  exact ⟨v.1, (mem_componentRows_iff_walk a v x v.1).2 (by
    cases v
    exact .refl)⟩

/-- The least row of a component on a legal adjacency fiber
(DOV Definition D:bridge-rep). -/
def leastComponentRow {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) : Fin n :=
  (componentRows a v).min' (componentRows_nonempty a x v)

/-- The least row is connected to the original vertex, by `Finset.min'_mem`
(DOV Definition D:bridge-graph). -/
theorem leastComponentRow_walk {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) :
    Walk δ x.val v (leastComponentRow a x v, v.2) := by
  -- The minimum belongs to the nonempty component row set.
  exact (mem_componentRows_iff_walk a v x _).1
    (Finset.min'_mem _ _)

/-- Reachable vertices in the same cell have identical component row sets, by
`walk_symm` and walk transitivity (DOV Definition D:bridge-graph). -/
theorem componentRows_eq_of_walk {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    {u v : Vertex n ℓ} (h : Walk δ x.val u v) :
    componentRows a u = componentRows a v := by
  have hc : u.2 = v.2 := walk_same_cell δ x.val h
  -- Concatenate the walk or its reverse with each component membership walk.
  ext i
  rw [mem_componentRows_iff_walk a u x, mem_componentRows_iff_walk a v x]
  constructor
  · intro hi
    have hv : Walk δ x.val v (i, u.2) := (walk_symm δ x.val h).trans hi
    simpa only [hc] using hv
  · intro hi
    have hu : Walk δ x.val u (i, v.2) := h.trans hi
    simpa only [hc] using hu

/-- The least row is unchanged along a walk, by `componentRows_eq_of_walk`
(DOV Definition D:bridge-rep). -/
theorem leastComponentRow_eq_of_walk {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    {u v : Vertex n ℓ} (h : Walk δ x.val u v) :
    leastComponentRow a x u = leastComponentRow a x v := by
  -- Equal finite row sets have equal minima.
  unfold leastComponentRow
  have he := componentRows_eq_of_walk a x h
  apply le_antisymm
  · apply Finset.min'_le
    rw [he]
    exact Finset.min'_mem _ _
  · apply Finset.min'_le
    rw [← he]
    exact Finset.min'_mem _ _

/-- The least row is a representative of its component, by `Finset.min'_le`
(DOV Definition D:bridge-rep). -/
theorem leastComponentRow_representative {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) : ComponentRepresentative a (leastComponentRow a x v, v.2) := by
  intro j hj h
  -- A smaller reachable row would contradict minimality.
  have hwalk : Walk δ x.val (leastComponentRow a x v, v.2) (j, v.2) := by
    change Relation.ReflTransGen (fun p q => adjacency δ x.val p q = true) _ _
    rw [x.property.1]
    exact h
  have hm : j ∈ componentRows a v := (mem_componentRows_iff_walk a v x j).2
    ((leastComponentRow_walk a x v).trans hwalk)
  exact (not_lt_of_ge (Finset.min'_le _ _ hm)) hj

/-- A connected representative equals the least component row, by
`leastComponentRow_representative` (DOV Definition D:bridge-rep). -/
theorem representative_unique {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) (j : Fin n)
    (h : Walk δ x.val v (j, v.2)) (hj : ComponentRepresentative a (j, v.2)) :
    j = leastComponentRow a x v := by
  -- Minimality gives one inequality; the representative condition gives the other.
  have hle : leastComponentRow a x v ≤ j := Finset.min'_le _ _
    ((mem_componentRows_iff_walk a v x j).2 h)
  apply le_antisymm
  · by_contra hn
    have hlt : leastComponentRow a x v < j := lt_of_not_ge hn
    apply hj _ hlt
    have hw := (walk_symm δ x.val h).trans (leastComponentRow_walk a x v)
    change Relation.ReflTransGen (fun p q => a p q = true) _ _
    simpa only [Walk, x.property.1] using hw
  · exact hle

/-- The unique least-row label of a vertex on a legal fiber, by
`leastComponentRow_representative` (DOV Definition D:bridge-rep). -/
def vertexLabel {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) : ComponentLabel a :=
  ⟨(leastComponentRow a x v, v.2), leastComponentRow_representative a x v⟩

/-- The reversed enumeration covers the interval between the extremal ranks,
by `component_interval` (DOV Definitions D:bridge-graph and D:bridge-rep). -/
theorem componentRowEnumeration_range_eq_Icc {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) :
    Set.range (componentRowEnumeration a v) =
      Set.Icc (leastComponentRow a x v) ((componentRows a v).max'
        (componentRows_nonempty a x v)) := by
  let s := componentRows a v
  let hs := componentRows_nonempty a x v
  let lo := s.min' hs
  let hi := s.max' hs
  rw [componentRowEnumeration_range]
  change (↑s : Set (Fin n)) = Set.Icc lo hi
  ext i
  constructor
  · intro hi_mem
    -- Every reachable row lies between the two extremal ranks.
    exact ⟨Finset.min'_le s i hi_mem, Finset.le_max' s i hi_mem⟩
  · intro hi_bounds
    -- Connect the extremal ranks through the original vertex and shorten the walk.
    have hlo := walk_symm δ x.val (leastComponentRow_walk a x v)
    have hhi : Walk δ x.val v (hi, v.2) :=
      (mem_componentRows_iff_walk a v x hi).1 (Finset.max'_mem s hs)
    exact (mem_componentRows_iff_walk a v x i).2
      ((leastComponentRow_walk a x v).trans
        (component_interval δ x.val v.2 hi_bounds.1 hi_bounds.2 (hlo.trans hhi)))

/-- Each row occurs in the reversed enumeration of its representative's
component, by `componentRowEnumeration_range_eq_Icc` (DOV Definition D:bridge-rep). -/
theorem vertex_mem_enumeration {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) :
    ∃ i, componentRowEnumeration a (vertexLabel a x v).val i = v.1 := by
  -- The walk back from the representative places the row between its extremal ranks.
  let w := (vertexLabel a x v).val
  have hv : v.1 ∈ componentRows a w :=
    (mem_componentRows_iff_walk a w x v.1).2
      (walk_symm δ x.val (leastComponentRow_walk a x v))
  apply (Set.mem_range).1
  rw [componentRowEnumeration_range_eq_Icc a x w]
  exact ⟨Finset.min'_le _ _ hv, Finset.le_max' _ _ hv⟩

/-- The index of a row in its unique representative's reversed enumeration
(DOV Definition D:bridge-rep). -/
def vertexIndex {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) : Fin (componentRows a (vertexLabel a x v).val).card :=
  Classical.choose (vertex_mem_enumeration a x v)

/-- The chosen enumeration index recovers the original row, by
`vertex_mem_enumeration` (DOV Definition D:bridge-rep). -/
theorem vertexIndex_row {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : Vertex n ℓ) :
    componentRowEnumeration a (vertexLabel a x v).val (vertexIndex a x v) = v.1 := by
  -- The choice is made from the established enumeration membership.
  exact Classical.choose_spec (vertex_mem_enumeration a x v)

/-- Assign each cell and row its path from the unique component sample
(DOV Definition D:bridge-rep). -/
def assignRows {n ℓ : ℕ} {δ : ℝ} (T : ℝ≥0)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Vertex n ℓ → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
  fun v => X (vertexLabel a x v) (vertexIndex a x v)

/-- Row assignment is measurable in the component sample, by coordinate
measurability and `vertexIndex_row` (DOV Definition D:bridge-rep). -/
theorem measurable_assignRows {n ℓ : ℕ} {δ : ℝ} (T : ℝ≥0)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measurable (assignRows T a x) := by
  -- Each output is a fixed projection on this adjacency fiber.
  apply Measurable.of_eval
  intro v
  exact (measurable_pi_apply (vertexIndex a x v)).comp
    (measurable_pi_apply (vertexLabel a x v))


/-- The row assignment has the observed endpoints almost surely, by
`ae_componentProductLaw_endpoints` and `vertexIndex_row`
(DOV Definition D:bridge-rep). -/
theorem ae_assignRows_endpoints {n ℓ : ℕ} {δ : ℝ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    ∀ᵐ X ∂componentProductLaw T hT a x, ∀ v : Vertex n ℓ,
      (assignRows T a x X v) ⟨0, le_rfl, hT.le⟩ = x.val v.1 v.2.castSucc ∧
      (assignRows T a x X v) ⟨T, T.val_nonneg, le_rfl⟩ = x.val v.1 v.2.succ := by
  -- The selected component coordinate has the corresponding grid endpoints.
  filter_upwards [ae_componentProductLaw_endpoints T hT a x] with X hX
  intro v
  have h := hX (vertexLabel a x v)
  have hr := vertexIndex_row a x v
  change componentRowEnumeration a (leastComponentRow a x v, v.2) (vertexIndex a x v) = v.1 at hr
  constructor
  · simpa [assignRows, componentEndpointPair, componentEndpoint, vertexLabel,
      hr, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using h.1 (vertexIndex a x v)
  · simpa [assignRows, componentEndpointPair, componentEndpoint, vertexLabel,
      hr, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using h.2.1 (vertexIndex a x v)


end
end PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
