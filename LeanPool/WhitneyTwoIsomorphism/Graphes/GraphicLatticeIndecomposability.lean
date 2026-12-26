/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.IntegralLatticeOrthogonality
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicLatticeMetric
public import LeanPool.WhitneyTwoIsomorphism.Graphes.EuclideanIncidenceLattices
public import LeanPool.WhitneyTwoIsomorphism.Graphes.EdgeVertexConnectivity
public import LeanPool.WhitneyTwoIsomorphism.Graphes.InducedComponents

/-! # Graphic Lattice Indecomposability -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

open Theorie Theorie.Reseaux
open scoped BigOperators Matrix

section CircuitBondIndecomposability

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem F3_signedCircuit_indecomposable [Finite V] (G : Network V E)
    (u : E → ℤ) (hu : IsSignedCircuit G u) :
    IsOrthogonallyIndecomposableVector G.intCycleLattice u := by
  let := Fintype.ofFinite V
  obtain ⟨hum, huc, C, hC, hs⟩ := hu
  apply unit_minimalSupport_indecomposable _ u hum
    (signedCircuit_ne_zero G ⟨hum, huc, C, hC, hs⟩) huc
  intro x hx hn hsub
  have hmin := D3_circuit_support_minimal G hC x hx hn (by
    intro e he
    by_contra hxe
    exact he ((hs e).mp (hsub e hxe)))
  intro e he
  exact (hmin e).mpr ((hs e).mp he)

omit [DecidableEq E] in theorem F3_signedBond_indecomposable (G : Network V E)
    (u : E → ℤ) (hu : IsSignedBond G u) :
    IsOrthogonallyIndecomposableVector G.intCutLattice u := by
  obtain ⟨S, hS, rfl⟩ := hu
  have hn : signedCut G S ≠ 0 := by
    obtain ⟨e, he⟩ := hS.1
    intro hz
    exact (signedCut_ne_zero_iff G S e).mpr he (congrFun hz e)
  apply unit_minimalSupport_indecomposable _ _
    (signedCut_mem_intCutLattice G S) hn (signedCut_values G S)
  intro x hx hxn hsub
  have hm := D4_bond_support_minimal G hS x hx hxn (by
    intro e he
    exact (signedCut_ne_zero_iff G S e).mp (hsub e he))
  intro e he
  exact (hm e).mpr ((signedCut_ne_zero_iff G S e).mp he)

end CircuitBondIndecomposability

section CutSeparation

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in theorem singleton_gradient_mem_separated_factor (G : Network V E)
    (S : Set E) (b v : V) (hv : v ≠ b)
    (hB : G.edgePartBoundary S ⊆ {b}) :
    signedCut G {v} ∈ supportedFactor G.intCutLattice S ∨
      signedCut G {v} ∈ supportedFactor G.intCutLattice Sᶜ := by
  classical
  have hm := signedCut_mem_intCutLattice G {v}
  have hinc (e : E) (he : signedCut G {v} e ≠ 0) :
      G.tail e = v ∨ G.head e = v := by
    by_contra hn
    push Not at hn
    exact he (by simp [signedCut, hn.1, hn.2])
  by_cases hs : v ∈ G.edgePartVertices S
  · left
    refine ⟨hm, ?_⟩
    intro e he
    by_contra hn
    have hb : v ∈ G.edgePartBoundary S :=
      ⟨hs, ⟨e, he, hinc e hn⟩⟩
    exact hv (by simpa using hB hb)
  · right
    refine ⟨hm, ?_⟩
    intro e he
    by_contra hn
    have hes : e ∈ S := by simpa using he
    exact hs ⟨e, hes, hinc e hn⟩

omit [Fintype E] in theorem F2_cut_supportedFactors_sup (G : Network V E)
    (S : Set E) (b : V) (hB : G.edgePartBoundary S ⊆ {b}) :
    supportedFactor G.intCutLattice S ⊔
      supportedFactor G.intCutLattice Sᶜ = G.intCutLattice := by
  classical
  apply le_antisymm
  · exact sup_le (supportedFactor_le _ _) (supportedFactor_le _ _)
  · intro x hx
    obtain ⟨p, hp⟩ := intCut_exists_potential G x hx
    let q : V → ℤ := fun v => p v - p b
    have hq : x = fun e => q (G.tail e) - q (G.head e) := by
      funext e
      rw [hp e]
      dsimp [q]
      ring
    rw [hq, potential_eq_sum_singleton_gradients G q]
    apply Submodule.sum_mem
    intro v _
    by_cases hv : v = b
    · subst v
      simp [q]
    · apply Submodule.smul_mem
      rcases singleton_gradient_mem_separated_factor G S b v hv hB with ha | hb
      · exact (le_sup_left : supportedFactor G.intCutLattice S ≤
          supportedFactor G.intCutLattice S ⊔ supportedFactor G.intCutLattice Sᶜ) ha
      · exact (le_sup_right : supportedFactor G.intCutLattice Sᶜ ≤
          supportedFactor G.intCutLattice S ⊔ supportedFactor G.intCutLattice Sᶜ) hb

end CutSeparation

section CycleSeparation

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in private theorem restrictVector_cycle_balance_off_separator (G : Network V E)
    (S : Set E) (b : V) (hB : G.edgePartBoundary S ⊆ {b})
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) (v : V) (hv : v ≠ b) :
    (G.incidence ℤ *ᵥ restrictVector S x) v = 0 := by
  classical
  change G.incidence ℤ *ᵥ x = 0 at hx
  by_cases hs : v ∈ G.edgePartVertices S
  · have heq : (G.incidence ℤ *ᵥ restrictVector S x) v =
        (G.incidence ℤ *ᵥ x) v := by
      change (∑ e, G.incidence ℤ v e * restrictVector S x e) =
        ∑ e, G.incidence ℤ v e * x e
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ S
      · simp [restrictVector, Set.indicator, he]
      · have hn : ¬ (G.tail e = v ∨ G.head e = v) := by
          intro hi
          exact hv (by simpa using hB ⟨hs, ⟨e, he, hi⟩⟩)
        have ht : G.tail e ≠ v := fun h => hn (Or.inl h)
        have hh : G.head e ≠ v := fun h => hn (Or.inr h)
        simp [Network.incidence, ht, hh]
    rw [heq, hx]
    rfl
  · change (∑ e, G.incidence ℤ v e * restrictVector S x e) = 0
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e ∈ S
    · have hn : ¬ (G.tail e = v ∨ G.head e = v) :=
        fun hi => hs ⟨e, he, hi⟩
      have ht : G.tail e ≠ v := fun h => hn (Or.inl h)
      have hh : G.head e ≠ v := fun h => hn (Or.inr h)
      simp [Network.incidence, ht, hh]
    · simp [restrictVector, Set.indicator, he]

end CycleSeparation

section CycleFactorGeneration

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem restrictVector_mem_cycle_of_separator [Finite V] (G : Network V E)
    (S : Set E) (b : V) (hB : G.edgePartBoundary S ⊆ {b})
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) :
    restrictVector S x ∈ G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  change G.incidence ℤ *ᵥ restrictVector S x = 0
  funext v
  change (G.incidence ℤ *ᵥ restrictVector S x) v = 0
  by_cases hv : v = b
  · subst v
    have hs := G.sum_incidence_mulVec_int (restrictVector S x)
    have hr : (∑ w ∈ (Finset.univ : Finset V).erase b,
        (G.incidence ℤ *ᵥ restrictVector S x) w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      exact restrictVector_cycle_balance_off_separator G S b hB x hx w
        (Finset.mem_erase.mp hw).1
    have hd := Finset.sum_erase_add (s := (Finset.univ : Finset V))
      (fun w => (G.incidence ℤ *ᵥ restrictVector S x) w) (Finset.mem_univ b)
    rw [hr, hs, zero_add] at hd
    exact hd
  · exact restrictVector_cycle_balance_off_separator G S b hB x hx v hv

omit [Fintype V] in
theorem F2_cycle_supportedFactors_sup [Finite V] (G : Network V E)
    (S : Set E) (b : V) (hB : G.edgePartBoundary S ⊆ {b}) :
    supportedFactor G.intCycleLattice S ⊔
      supportedFactor G.intCycleLattice Sᶜ = G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  apply le_antisymm
  · exact sup_le (supportedFactor_le _ _) (supportedFactor_le _ _)
  · intro x hx
    apply Submodule.mem_sup.mpr
    refine ⟨restrictVector S x, ?_, restrictVector Sᶜ x, ?_,
      restrictVector_add_compl S x⟩
    · apply (mem_supportedFactor _ _ _).mpr
      refine ⟨restrictVector_mem_cycle_of_separator G S b hB x hx, ?_⟩
      intro e he
      simp [restrictVector, Set.indicator, he]
    · have hBc : G.edgePartBoundary Sᶜ ⊆ {b} := by
        rw [G.edgePartBoundary_compl]
        exact hB
      apply (mem_supportedFactor _ _ _).mpr
      refine ⟨restrictVector_mem_cycle_of_separator G Sᶜ b hBc x hx, ?_⟩
      intro e he
      simp [restrictVector, Set.indicator, he]

end CycleFactorGeneration

section CutVertexPartition

variable {V E : Type*}

/-- Deleting the specified vertex leaves at least two connected components. -/
def IsCutVertex (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (b : V) : Prop :=
  ∃ C D : ((G.simpleSupport hl).induce ({b} : Set V)ᶜ).ConnectedComponent,
    C ≠ D

/-- A loopless network with no cut vertex. -/
def IsNonseparable (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) : Prop :=
  ∀ b : V, ¬ IsCutVertex G hl b

theorem cutVertex_exists_partition (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (b : V)
    (hb : IsCutVertex G hl b) :
    ∃ S : Set E, G.edgePartBoundary S ⊆ {b} ∧
      ∃ u v : V, u ≠ b ∧ v ≠ b ∧
        (∀ e : E, G.tail e = u ∨ G.head e = u → e ∈ S) ∧
        (∀ e : E, G.tail e = v ∨ G.head e = v → e ∉ S) := by
  classical
  obtain ⟨C, D, hCD⟩ := hb
  let R : Set V := ({b} : Set V)ᶜ
  let H := G.simpleSupport hl
  let U := componentVertices H R C
  let W := componentVertices H R D
  obtain ⟨u, hu⟩ := componentVertices_nonempty H R C
  obtain ⟨v, hv⟩ := componentVertices_nonempty H R D
  have hub : u ≠ b := by
    simpa [R] using componentVertices_subset H R C hu
  have hvb : v ≠ b := by
    simpa [R] using componentVertices_subset H R D hv
  have hboundary : vertexBoundary H U ⊆ ({b} : Set V) := by
    simpa [R, U, H] using vertexBoundary_componentVertices_subset H R C
  refine ⟨G.incidentEdgePart U, ?_, u, v, hub, hvb, ?_, ?_⟩
  · exact (G.edgePartBoundary_incident_subset hl U).trans hboundary
  · intro e he
    rcases he with he | he
    · exact Or.inl (he.symm ▸ hu)
    · exact Or.inr (he.symm ▸ hu)
  · intro e he hm
    have hvn : v ∉ U := fun h =>
      Set.disjoint_left.mp (componentVertices_disjoint H hCD) h hv
    rcases he with he | he <;> rcases hm with hm | hm
    · exact hvn (he ▸ hm)
    · exact not_adj_componentVertices H hCD hm hv (Or.inr ⟨e, he, rfl⟩)
    · exact not_adj_componentVertices H hCD hm hv (Or.inl ⟨e, rfl, he⟩)
    · exact hvn (he ▸ hm)

end CutVertexPartition

section CutFactorNontriviality

variable {V E : Type*} [Fintype V]

omit [Fintype V] in theorem singleton_gradient_ne_zero_of_incident (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (v : V)
    (hv : ∃ e : E, G.tail e = v ∨ G.head e = v) :
    signedCut G {v} ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := hv
  intro hz
  have h := congrFun hz e
  change signedCut G {v} e = 0 at h
  rcases he with he | he
  · have hn : G.head e ≠ v := fun hn => hl e (he.trans hn.symm)
    simp [signedCut, he, hn] at h
  · have hn : G.tail e ≠ v := fun hn => hl e (hn.trans he.symm)
    simp [signedCut, he, hn] at h

theorem cut_supportedFactor_ne_bot_of_vertex (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (S : Set E) (v : V)
    (hv : ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hs : ∀ e : E, G.tail e = v ∨ G.head e = v → e ∈ S) :
    supportedFactor G.intCutLattice S ≠ ⊥ := by
  classical
  have hm : signedCut G {v} ∈ supportedFactor G.intCutLattice S := by
    refine ⟨signedCut_mem_intCutLattice G {v}, ?_⟩
    intro e he
    have ht : G.tail e ≠ v := fun h => he (hs e (Or.inl h))
    have hh : G.head e ≠ v := fun h => he (hs e (Or.inr h))
    simp [signedCut, ht, hh]
  intro hz
  rw [hz, Submodule.mem_bot] at hm
  exact singleton_gradient_ne_zero_of_incident G hl v hv hm

end CutFactorNontriviality

section CutVertexDecomposition

variable {V E : Type*} [Fintype V] [Fintype E]

theorem F2_cut_decomposable_of_cutVertex (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (b : V) (hb : IsCutVertex G hl b) :
    IsOrthogonallyDecomposable G.intCutLattice := by
  obtain ⟨S, hB, u, v, _, _, hu, hv⟩ := cutVertex_exists_partition G hl b hb
  refine ⟨supportedFactor G.intCutLattice S,
    supportedFactor G.intCutLattice Sᶜ, ?_, ?_,
    F2_cut_supportedFactors_sup G S b hB,
    supportedFactors_compl_orthogonal _ _⟩
  · exact cut_supportedFactor_ne_bot_of_vertex G hl S u (hi u) hu
  · exact cut_supportedFactor_ne_bot_of_vertex G hl Sᶜ v (hi v) hv

end CutVertexDecomposition

section IncidentRankBound

variable {V E : Type*} [Fintype V]

omit [Fintype V] in private theorem restricted_reaches_eq_of_not_incident (G : Network V E)
    (S : Finset E) (v w : V)
    (hv : ∀ e ∈ S, G.tail e ≠ v ∧ G.head e ≠ v)
    (hr : (G.restrictEdges S).Reaches v w) : v = w := by
  induction hr with
  | refl => rfl
  | tail hpath hadj ih =>
    subst_vars
    rcases hadj with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · exact False.elim ((hv e.val e.property).1 ht)
    · exact False.elim ((hv e.val e.property).2 hh)

/-- The finite set of endpoints incident to some edge of a network. -/
noncomputable def incidentVerticesFinset (G : Network V E)
    (S : Finset E) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ e ∈ S, G.tail e = v ∨ G.head e = v)

theorem mem_incidentVerticesFinset (G : Network V E)
    (S : Finset E) (v : V) :
    v ∈ incidentVerticesFinset G S ↔
      ∃ e ∈ S, G.tail e = v ∨ G.head e = v := by
  classical
  simp [incidentVerticesFinset]

end IncidentRankBound

section ComponentCount

variable {V E : Type*} [Fintype V]

private theorem component_count_ge_outside_add_one (G : Network V E)
    (S : Finset E) (a : V) (ha : a ∈ incidentVerticesFinset G S) :
    Fintype.card V - (incidentVerticesFinset G S).card + 1 ≤
      Nat.card (G.restrictEdges S).connectivityGraph.ConnectedComponent := by
  classical
  let U := incidentVerticesFinset G S
  let T := insert a (Finset.univ \ U)
  let H := (G.restrictEdges S).connectivityGraph
  have hout (v : V) (hv : v ∉ U) :
      ∀ e ∈ S, G.tail e ≠ v ∧ G.head e ≠ v := by
    intro e he
    constructor
    · intro h
      exact hv ((mem_incidentVerticesFinset G S v).mpr ⟨e, he, Or.inl h⟩)
    · intro h
      exact hv ((mem_incidentVerticesFinset G S v).mpr ⟨e, he, Or.inr h⟩)
  let f : T → H.ConnectedComponent := fun v => H.connectedComponentMk v.val
  have hf : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    have hr : (G.restrictEdges S).Reaches v.val w.val :=
      ((G.restrictEdges S).connectivityGraph_reachable _ _).mp
        (SimpleGraph.ConnectedComponent.exact he)
    by_cases hv : v.val ∈ U
    · have hve : v.val = a := by
        have hm := Finset.mem_insert.mp v.property
        exact hm.resolve_right (fun h => (Finset.mem_sdiff.mp h).2 hv)
      by_cases hw : w.val ∈ U
      · have hwe : w.val = a := by
          have hm := Finset.mem_insert.mp w.property
          exact hm.resolve_right (fun h => (Finset.mem_sdiff.mp h).2 hw)
        exact hve.trans hwe.symm
      · exact (restricted_reaches_eq_of_not_incident G S _ _ (hout _ hw)
          ((G.restrictEdges S).reaches_reverse_path hr)).symm
    · exact restricted_reaches_eq_of_not_incident G S _ _ (hout _ hv) hr
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  have hna : a ∉ Finset.univ \ U := by simp [U, ha]
  have ht : T.card = Fintype.card V - U.card + 1 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem hna, Finset.card_sdiff_of_subset (Finset.subset_univ U),
        Finset.card_univ]
  rw [ht] at hc
  exact hc

end ComponentCount

section IndexedDegreeCounting

variable {V E : Type*} [Fintype V]

theorem edgeRank_lt_incident_card (G : Network V E)
    (S : Finset E) (hS : S.Nonempty) :
    G.edgeRank S < (incidentVerticesFinset G S).card := by
  classical
  obtain ⟨e, he⟩ := hS
  have ha : G.tail e ∈ incidentVerticesFinset G S :=
    (mem_incidentVerticesFinset G S _).mpr ⟨e, he, Or.inl rfl⟩
  have hc := component_count_ge_outside_add_one G S _ ha
  have hu := Finset.card_le_card (Finset.subset_univ (incidentVerticesFinset G S))
  rw [Finset.card_univ] at hu
  have hp := Finset.card_pos.mpr ⟨G.tail e, ha⟩
  rw [G.edgeRank_eq_card_sub_components]
  omega

theorem sum_restrictedDegree (G : Network V E) (S : Finset E) :
    (∑ v : V, restrictedDegree G S v) = 2 * S.card := by
  classical
  unfold restrictedDegree
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ S, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_add_distrib]
      simp [eq_comm]
    _ = 2 * S.card := by simp [Nat.mul_comm]

private theorem restrictedDegree_eq_zero_of_not_incident (G : Network V E)
    (S : Finset E) (v : V) (hv : v ∉ incidentVerticesFinset G S) :
    restrictedDegree G S v = 0 := by
  classical
  unfold restrictedDegree
  apply Finset.sum_eq_zero
  intro e he
  have ht : G.tail e ≠ v := fun h =>
    hv ((mem_incidentVerticesFinset G S v).mpr ⟨e, he, Or.inl h⟩)
  have hh : G.head e ≠ v := fun h =>
    hv ((mem_incidentVerticesFinset G S v).mpr ⟨e, he, Or.inr h⟩)
  simp [ht, hh]

end IndexedDegreeCounting

section CircuitByDegree

variable {V E : Type*} [Fintype V]

private theorem restrictedDegree_pos_of_incident (G : Network V E)
    (S : Finset E) (v : V) (hv : v ∈ incidentVerticesFinset G S) :
    0 < restrictedDegree G S v := by
  classical
  obtain ⟨e, he, hi⟩ := (mem_incidentVerticesFinset G S v).mp hv
  unfold restrictedDegree
  have hp : 0 < ((if G.tail e = v then 1 else 0) +
      (if G.head e = v then 1 else 0) : ℕ) := by
    rcases hi with h | h <;> simp [h]
  exact lt_of_lt_of_le hp (Finset.single_le_sum (f := fun i : E => ((if G.tail i
      = v then 1 else 0) + (if G.head i = v then 1 else 0) : ℕ)) (fun i _ => Nat.zero_le _) he)

theorem exists_circuit_of_degree_except_one [Finite E] [DecidableEq E] (G : Network V E)
    (S : Finset E) (b : V) (hS : S.Nonempty)
    (hd : ∀ v ∈ incidentVerticesFinset G S, v ≠ b →
      2 ≤ restrictedDegree G S v) :
    ∃ C : Finset E, C ⊆ S ∧ IsCircuit G C := by
  classical
  let := Fintype.ofFinite E
  apply exists_circuit_subset_of_not_forest G S
  intro hf
  let U := incidentVerticesFinset G S
  have hr := edgeRank_lt_incident_card G S hS
  have hi := (G.isEdgeIndependent_iff_forest S).mpr hf
  change G.edgeRank S = S.card at hi
  rw [hi] at hr
  change S.card < U.card at hr
  have hsum : (∑ v ∈ U, restrictedDegree G S v) = 2 * S.card := by
    rw [← sum_restrictedDegree G S]
    apply Finset.sum_subset (Finset.subset_univ U)
    intro v _ hv
    exact restrictedDegree_eq_zero_of_not_incident G S v hv
  have hle : (∑ v ∈ U, if v = b then (1 : ℕ) else 2) ≤
      ∑ v ∈ U, restrictedDegree G S v := by
    apply Finset.sum_le_sum
    intro v hv
    by_cases h : v = b
    · simpa [h] using (Nat.succ_le_of_lt (restrictedDegree_pos_of_incident G S v hv))
    · simpa [h] using hd v hv h
  have hcount : U.card * 2 ≤
      (∑ v ∈ U, if v = b then (1 : ℕ) else 2) + 1 := by
    by_cases hb : b ∈ U
    · have he := Finset.sum_erase_add (s := U)
        (fun v => if v = b then (1 : ℕ) else 2) hb
      have hc : (∑ v ∈ U.erase b, if v = b then (1 : ℕ) else 2) =
          (U.erase b).card * 2 := by
        rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro v hv
        simp [(Finset.mem_erase.mp hv).1]
      rw [hc, ite_eq_left rfl, Finset.card_erase_of_mem hb] at he
      have hp := Finset.card_pos.mpr ⟨b, hb⟩
      omega
    · have he : (∑ v ∈ U, if v = b then (1 : ℕ) else 2) = U.card * 2 := by
        rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro v hv
        have hn : v ≠ b := fun h => hb (h ▸ hv)
        simp [hn]
      omega
  omega

end CircuitByDegree

section CycleFactorNontriviality

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem cycle_supportedFactor_ne_bot_of_circuit [Finite V] (G : Network V E)
    (S : Set E) (C : Finset E) (hC : IsCircuit G C)
    (hs : ∀ e ∈ C, e ∈ S) :
    supportedFactor G.intCycleLattice S ≠ ⊥ := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨e, he⟩ := D1_circuit_nonempty G hC
  obtain ⟨x, hx, hxe, hxs⟩ := D3_exists_signed_circuit G hC he
  have hm : x ∈ supportedFactor G.intCycleLattice S := by
    refine ⟨hx.1, ?_⟩
    intro f hf
    by_contra hn
    exact hf (hs f ((hxs f).mp hn))
  intro hz
  rw [hz, Submodule.mem_bot] at hm
  rw [hm] at hxe
  norm_num at hxe

omit [DecidableEq E] in
theorem cycle_supportedFactor_ne_bot_of_degree (G : Network V E)
    (S : Finset E) (b : V) (hS : S.Nonempty)
    (hd : ∀ v ∈ incidentVerticesFinset G S, v ≠ b →
      2 ≤ restrictedDegree G S v) :
    supportedFactor G.intCycleLattice (↑S : Set E) ≠ ⊥ := by
  classical
  obtain ⟨C, hCS, hC⟩ := exists_circuit_of_degree_except_one G S b hS hd
  exact cycle_supportedFactor_ne_bot_of_circuit G (↑S : Set E) C hC
    (fun e he => hCS he)

end CycleFactorNontriviality

section SeparatedDegree

variable {V E : Type*} [Fintype V] [Fintype E]

theorem restrictedDegree_eq_full_of_separator (G : Network V E)
    (S : Finset E) (b v : V)
    (hB : G.edgePartBoundary (↑S : Set E) ⊆ {b})
    (hv : v ∈ incidentVerticesFinset G S) (hvb : v ≠ b) :
    restrictedDegree G S v = restrictedDegree G Finset.univ v := by
  classical
  obtain ⟨e, he, hi⟩ := (mem_incidentVerticesFinset G S v).mp hv
  unfold restrictedDegree
  apply Finset.sum_subset (Finset.subset_univ S)
  intro f _ hf
  have hn : ¬ (G.tail f = v ∨ G.head f = v) := by
    intro hj
    have hb : v ∈ G.edgePartBoundary (↑S : Set E) :=
      ⟨⟨e, he, hi⟩, ⟨f, hf, hj⟩⟩
    exact hvb (by simpa using hB hb)
  have ht : G.tail f ≠ v := fun h => hn (Or.inl h)
  have hh : G.head f ≠ v := fun h => hn (Or.inr h)
  simp [ht, hh]

omit [Fintype V] in
theorem cycle_supportedFactor_ne_bot_of_separator [Finite V]
    (G : Network V E) (S : Finset E) (b : V)
    (hB : G.edgePartBoundary (↑S : Set E) ⊆ {b})
    (hS : S.Nonempty)
    (hd : ∀ v : V, 2 ≤ restrictedDegree G Finset.univ v) :
    supportedFactor G.intCycleLattice (↑S : Set E) ≠ ⊥ := by
  classical
  let := Fintype.ofFinite V
  apply cycle_supportedFactor_ne_bot_of_degree G S b hS
  intro v hv hne
  rw [restrictedDegree_eq_full_of_separator G S b v hB hv hne]
  exact hd v

end SeparatedDegree

section CycleCutVertexDecomposition

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
private theorem exists_incident_of_minDegree [Finite V]
    (G : Network V E) (v : V)
    (hd : 2 ≤ restrictedDegree G Finset.univ v) :
    ∃ e : E, G.tail e = v ∨ G.head e = v := by
  classical
  let := Fintype.ofFinite V
  by_contra hn
  have hz : restrictedDegree G Finset.univ v = 0 := by
    apply restrictedDegree_eq_zero_of_not_incident
    intro hv
    obtain ⟨e, _, he⟩ := (mem_incidentVerticesFinset G Finset.univ v).mp hv
    exact hn ⟨e, he⟩
  omega

omit [DecidableEq E] [Fintype V] in
theorem F2_cycle_decomposable_of_cutVertex [Finite V] (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hd : ∀ v : V, 2 ≤ restrictedDegree G Finset.univ v)
    (b : V) (hb : IsCutVertex G hl b) :
    IsOrthogonallyDecomposable G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨S, hB, u, v, _, _, hu, hv⟩ := cutVertex_exists_partition G hl b hb
  obtain ⟨e, he⟩ := exists_incident_of_minDegree G u (hd u)
  obtain ⟨f, hf⟩ := exists_incident_of_minDegree G v (hd v)
  let A := Finset.univ.filter (fun i : E => i ∈ S)
  let B := Finset.univ.filter (fun i : E => i ∉ S)
  have hA : (↑A : Set E) = S := by ext i; simp [A]
  have hBc : (↑B : Set E) = Sᶜ := by ext i; simp [B]
  have ha : A.Nonempty := ⟨e, by simp [A, hu e he]⟩
  have hbB : B.Nonempty := ⟨f, by simp [B, hv f hf]⟩
  have hba : G.edgePartBoundary (↑A : Set E) ⊆ {b} := by rw [hA]; exact hB
  have hbb : G.edgePartBoundary (↑B : Set E) ⊆ {b} := by
    rw [hBc, G.edgePartBoundary_compl]
    exact hB
  have hnA := cycle_supportedFactor_ne_bot_of_separator G A b hba ha hd
  have hnB := cycle_supportedFactor_ne_bot_of_separator G B b hbb hbB hd
  rw [hA] at hnA
  rw [hBc] at hnB
  exact ⟨supportedFactor G.intCycleLattice S,
    supportedFactor G.intCycleLattice Sᶜ, hnA, hnB,
    F2_cycle_supportedFactors_sup G S b hB,
    supportedFactors_compl_orthogonal _ _⟩

end CycleCutVertexDecomposition

section SingletonBond

variable {V E : Type*} [Fintype E]

omit [Fintype E] in theorem preconnected_delete_of_not_cutVertex (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (v : V)
    (hv : ¬ IsCutVertex G hl v) :
    ((G.simpleSupport hl).induce ({v} : Set V)ᶜ).Preconnected := by
  intro a b
  apply SimpleGraph.ConnectedComponent.exact
  by_contra hn
  exact hv ⟨_, _, hn⟩

theorem singleton_cut_isBond_of_not_cutVertex (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (v : V)
    (hv : ¬ IsCutVertex G hl v)
    (hne : (G.cutEdges {v}).Nonempty) :
    IsBond G (G.cutEdges {v}) := by
  classical
  refine ⟨hne, ⟨{v}, rfl⟩, ?_⟩
  intro T hT hsub
  have hadj (a b : ↥(({v} : Set V)ᶜ))
      (hab : ((G.simpleSupport hl).induce ({v} : Set V)ᶜ).Adj a b) :
      (a.val ∈ T ↔ b.val ∈ T) := by
    change G.Adj a.val b.val at hab
    have ha : a.val ≠ v := by intro h; exact a.property (Set.mem_singleton_iff.mpr h)
    have hb : b.val ≠ v := by intro h; exact b.property (Set.mem_singleton_iff.mpr h)
    rcases hab with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · by_contra hn
      have he : e ∈ G.cutEdges T := (G.mem_cutEdges T e).mpr (by simpa [ht, hh] using hn)
      have hs := (G.mem_cutEdges {v} e).mp (hsub he)
      exact hs (by simp [ht, hh, ha, hb])
    · by_contra hn
      have he : e ∈ G.cutEdges T := (G.mem_cutEdges T e).mpr (by rw [ht, hh]; tauto)
      have hs := (G.mem_cutEdges {v} e).mp (hsub he)
      exact hs (by simp [ht, hh, ha, hb])
  have hconst (a b : ↥(({v} : Set V)ᶜ)) : a.val ∈ T ↔ b.val ∈ T := by
    have hr := preconnected_delete_of_not_cutVertex G hl v hv a b
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hadj _ _ hab)
  obtain ⟨e, he⟩ := hT
  have heT := (G.mem_cutEdges T e).mp he
  have hev := (G.mem_cutEdges {v} e).mp (hsub he)
  apply Finset.Subset.antisymm hsub
  intro f hf
  have hfv := (G.mem_cutEdges {v} f).mp hf
  apply (G.mem_cutEdges T f).mpr
  simp only [Set.mem_singleton_iff] at hev hfv
  by_cases het : G.tail e = v <;> by_cases hft : G.tail f = v
  · have heh : G.head e ≠ v := by tauto
    have hfh : G.head f ≠ v := by tauto
    have hc := hconst ⟨G.head e, by simpa using heh⟩ ⟨G.head f, by simpa using hfh⟩
    change G.head e ∈ T ↔ G.head f ∈ T at hc
    rw [het] at heT
    rw [hft]
    tauto
  · have heh : G.head e ≠ v := by tauto
    have hfh : G.head f = v := by tauto
    have hc := hconst ⟨G.head e, by simpa using heh⟩ ⟨G.tail f, by simpa using hft⟩
    change G.head e ∈ T ↔ G.tail f ∈ T at hc
    rw [het] at heT
    rw [hfh]
    tauto
  · have heh : G.head e = v := by tauto
    have hfh : G.head f ≠ v := by tauto
    have hc := hconst ⟨G.tail e, by simpa using het⟩ ⟨G.head f, by simpa using hfh⟩
    change G.tail e ∈ T ↔ G.head f ∈ T at hc
    rw [heh] at heT
    rw [hft]
    tauto
  · have heh : G.head e = v := by tauto
    have hfh : G.head f = v := by tauto
    have hc := hconst ⟨G.tail e, by simpa using het⟩ ⟨G.tail f, by simpa using hft⟩
    change G.tail e ∈ T ↔ G.tail f ∈ T at hc
    rw [heh] at heT
    rw [hfh]
    tauto

end SingletonBond

section AdjacentGradients

variable {V E : Type*} [Fintype E]

omit [Fintype E] in private theorem singleton_gradients_coordinate_nonpos (G : Network V E)
    (u v : V) (hne : u ≠ v) (e : E) :
    signedCut G {u} e * signedCut G {v} e ≤ 0 := by
  classical
  unfold signedCut
  simp only [Set.mem_singleton_iff]
  split <;> split <;> split <;> split <;> simp_all

theorem singleton_gradients_dot_neg_of_adj (G : Network V E)
    (u v : V) (hne : u ≠ v) (ha : G.Adj u v) :
    dotProduct (signedCut G {u}) (signedCut G {v}) < 0 := by
  classical
  obtain ⟨e, he⟩ : ∃ e : E, signedCut G {u} e * signedCut G {v} e = -1 := by
    rcases ha with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · exact ⟨e, by simp [signedCut, ht, hh, hne, Ne.symm hne]⟩
    · exact ⟨e, by simp [signedCut, ht, hh, hne, Ne.symm hne]⟩
  unfold dotProduct
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset E))
    (f := fun i => signedCut G {u} i * signedCut G {v} i)
    (Finset.mem_univ e)
  have hn : (∑ i ∈ (Finset.univ : Finset E).erase e,
      signedCut G {u} i * signedCut G {v} i) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => singleton_gradients_coordinate_nonpos G u v hne i)
  rw [he] at hs
  omega

end AdjacentGradients

section SingletonFactors

variable {V E : Type*} [Fintype V] [Fintype E]

theorem singleton_gradient_mem_factor (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hn : IsNonseparable G hl)
    (A B : Submodule ℤ (E → ℤ))
    (hL : A ⊔ B = G.intCutLattice)
    (ho : LatticeOrthogonal A B) (v : V) :
    signedCut G {v} ∈ A ∨ signedCut G {v} ∈ B := by
  classical
  by_cases hz : signedCut G {v} = 0
  · exact Or.inl (hz.symm ▸ A.zero_mem)
  have he : (G.cutEdges {v}).Nonempty := by
    by_contra he
    apply hz
    funext e
    by_contra hne
    exact he ⟨e, (signedCut_ne_zero_iff G {v} e).mp hne⟩
  have hb := singleton_cut_isBond_of_not_cutVertex G hl v (hn v) he
  exact indecomposableVector_mem_factor G.intCutLattice A B hL ho _
    (F3_signedBond_indecomposable G _ ⟨{v}, hb, rfl⟩)

theorem singleton_gradient_mem_left_of_adj (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hn : IsNonseparable G hl)
    (A B : Submodule ℤ (E → ℤ))
    (hL : A ⊔ B = G.intCutLattice)
    (ho : LatticeOrthogonal A B) (u v : V)
    (hu : signedCut G {u} ∈ A) (ha : G.Adj u v) :
    signedCut G {v} ∈ A := by
  by_cases he : u = v
  · simpa only [← he] using hu
  rcases singleton_gradient_mem_factor G hl hn A B hL ho v with hv | hv
  · exact hv
  · exact False.elim ((ne_of_lt (singleton_gradients_dot_neg_of_adj G u v he ha))
      (ho _ hu _ hv))

end SingletonFactors

section CutIndecomposability

variable {V E : Type*} [Fintype V] [Fintype E]

theorem cutLattice_le_factor_of_singleton (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hn : IsNonseparable G hl)
    (hc : ∀ u v : V, G.Reaches u v)
    (A B : Submodule ℤ (E → ℤ))
    (hL : A ⊔ B = G.intCutLattice)
    (ho : LatticeOrthogonal A B) (u : V)
    (hu : signedCut G {u} ∈ A) :
    G.intCutLattice ≤ A := by
  have hall (v : V) : signedCut G {v} ∈ A := by
    have hr := hc u v
    induction hr with
    | refl => exact hu
    | tail _ ha ih =>
      exact singleton_gradient_mem_left_of_adj G hl hn A B hL ho _ _ ih ha
  intro x hx
  obtain ⟨p, hp⟩ := intCut_eq_sum_singleton_gradients G x hx
  rw [hp]
  exact A.sum_mem (fun v _ => A.smul_mem (p v) (hall v))

theorem F4_cut_indecomposable_of_nonseparable (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hn : IsNonseparable G hl) :
    IsOrthogonallyIndecomposable G.intCutLattice := by
  classical
  rintro ⟨A, B, hA, hB, hL, ho⟩
  by_cases hv : Nonempty V
  · obtain ⟨u⟩ := hv
    rcases singleton_gradient_mem_factor G hl hn A B hL ho u with hu | hu
    · have hle := cutLattice_le_factor_of_singleton G hl hn hc A B hL ho u hu
      apply hB
      apply le_antisymm _ bot_le
      have hbA : B ≤ A := by
        apply le_trans _ hle
        rw [← hL]
        exact le_sup_right
      exact le_trans (le_inf hbA le_rfl) (disjoint_iff.mp (latticeOrthogonal_disjoint ho)).le
    · have hle := cutLattice_le_factor_of_singleton G hl hn hc B A
        (by rw [sup_comm, hL]) (latticeOrthogonal_symm ho) u hu
      apply hA
      apply le_antisymm _ bot_le
      have haB : A ≤ B := by
        apply le_trans _ hle
        rw [← hL]
        exact le_sup_left
      exact le_trans (le_inf le_rfl haB) (disjoint_iff.mp (latticeOrthogonal_disjoint ho)).le
  · apply hA
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    funext e
    exact False.elim (hv ⟨G.tail e⟩)

end CutIndecomposability

section CutEquivalence

variable {V E : Type*} [Fintype V] [Fintype E]

theorem F4_nonseparable_iff_cut_indecomposable (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v) :
    IsNonseparable G hl ↔ IsOrthogonallyIndecomposable G.intCutLattice := by
  constructor
  · exact F4_cut_indecomposable_of_nonseparable G hl hc
  · intro hn b hb
    exact hn (F2_cut_decomposable_of_cutVertex G hl hi b hb)

end CutEquivalence

section IntegralAnnihilator
variable {V E : Type*} [Fintype V] [Fintype E]

theorem intCut_mem_of_cycle_annihilator (G : Network V E)
    (z : E → ℤ)
    (hz : ∀ x ∈ G.intCycleLattice, dotProduct x z = 0) :
    z ∈ G.intCutLattice := by
  classical
  let C := euclideanCycleSpan G
  let K := euclideanCutSpan G
  let w := integralEmbedding z
  have hw : w ∈ Cᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    have hs : C ≤ (Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ E)))ᗮ := by
      change Submodule.span ℝ (euclideanLattice G.intCycleLattice : Set (EuclideanSpace ℝ E)) ≤ _
      apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice y).mp hy
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      change inner ℝ (integralEmbedding x) (integralEmbedding z) = 0
      rw [integralEmbedding_inner]
      exact_mod_cast hz x hx
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hy)
  have htop : C ⊔ K = ⊤ := (euclideanSpans_isCompl G).sup_eq_top
  have hm : w ∈ C ⊔ K := by rw [htop]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
  have hwa := (Submodule.mem_orthogonal _ _).mp hw a ha
  have hba := euclideanSpans_orthogonal G b a hb ha
  have hab0 : inner ℝ a b = 0 := inner_eq_zero_symm.mpr hba
  rw [← hab, inner_add_right, hab0, add_zero] at hwa
  have ha0 : a = 0 := inner_self_eq_zero.mp hwa
  have hk : w ∈ K := by
    rw [← hab, ha0, zero_add]
    exact hb
  change integralEmbedding z ∈ euclideanCutSpan G at hk
  rw [euclideanCutSpan_eq_historical G] at hk
  change realEdgeCoordinates (integralEmbedding z) ∈ G.cutSpace ℝ at hk
  rw [realEdgeCoordinates_integralEmbedding] at hk
  exact (intCutLattice_iff_realCut G z).mpr hk

end IntegralAnnihilator

section ProjectionDuality
variable {V E : Type*} [Fintype V] [Fintype E]

theorem restrictVector_cut_of_cycle_stable (G : Network V E)
    (S : Set E)
    (hs : ∀ x ∈ G.intCycleLattice, restrictVector S x ∈ G.intCycleLattice)
    (y : E → ℤ) (hy : y ∈ G.intCutLattice) :
    restrictVector S y ∈ G.intCutLattice := by
  apply intCut_mem_of_cycle_annihilator G
  intro x hx
  rw [← restrictVector_dot_swap]
  exact intCycle_dot_intCut_zero G _ y (hs x hx) hy

end ProjectionDuality

section CycleFactorSupports
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype V] in
theorem cycle_factors_conformal [Finite V] (G : Network V E)
    (A B : Submodule ℤ (E → ℤ))
    (hL : A ⊔ B = G.intCycleLattice) (ho : LatticeOrthogonal A B)
    (x y : E → ℤ) (hx : x ∈ A) (hy : y ∈ B) :
    Conformal x (x + y) ∧ Conformal y (x + y) := by
  classical
  let := Fintype.ofFinite V
  have hm : x + y ∈ G.intCycleLattice := by
    rw [← hL]
    exact Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩
  obtain ⟨ys, hsum, hs⟩ := D5_conformal_circuit_decomposition G (x + y) hm
  have hsplit : ∀ u ∈ ys, (u ∈ A ∨ u ∈ B) ∧ Conformal u (x + y) := by
    intro u hu
    obtain ⟨_, hc, hco⟩ := hs u hu
    exact ⟨indecomposableVector_mem_factor _ A B hL ho u (F3_signedCircuit_indecomposable G u hc),
        hco⟩
  obtain ⟨a, b, ha, hb, hab, hca, hcb⟩ := conformal_list_sum_split A B (x + y) ys hsplit
  have he : x + y = a + b := (hab.trans hsum).symm
  have hz : (x - a) + (y - b) = 0 := by
    rw [sub_add_sub_comm, he, sub_self]
  obtain ⟨hxa0, hyb0⟩ := Submodule.disjoint_iff_add_eq_zero.mp (latticeOrthogonal_disjoint ho)
      (A.sub_mem hx ha) (B.sub_mem hy hb) hz
  have hxa := sub_eq_zero.mp hxa0
  have hyb := sub_eq_zero.mp hyb0
  exact ⟨hxa.symm ▸ hca, hyb.symm ▸ hcb⟩

omit [DecidableEq E] [Fintype V] in
theorem cycle_factors_disjoint_coordinates [Finite V] (G : Network V E)
    (A B : Submodule ℤ (E → ℤ))
    (hL : A ⊔ B = G.intCycleLattice) (ho : LatticeOrthogonal A B)
    (x y : E → ℤ) (hx : x ∈ A) (hy : y ∈ B) (e : E) :
    x e = 0 ∨ y e = 0 := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨hp, hq⟩ := cycle_factors_conformal G A B hL ho x y hx hy
  obtain ⟨hr, ht⟩ := cycle_factors_conformal G A B hL ho x (-y) hx (B.neg_mem hy)
  have hp1 := hp e
  have hq1 := hq e
  have hr1 := hr e
  have ht1 := ht e
  simp only [Pi.add_apply, Pi.neg_apply] at hp1 hq1 hr1 ht1
  omega

end CycleFactorSupports

section StablePartition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype V] in
theorem cycle_decomposition_exists_stable_partition [Finite V] (G : Network V E)
    (hd : IsOrthogonallyDecomposable G.intCycleLattice) :
    ∃ S : Set E, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ z ∈ G.intCycleLattice, restrictVector S z ∈ G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨A, B, ha, hb, hL, ho⟩ := hd
  let S : Set E := {e | ∃ x ∈ A, x e ≠ 0}
  have hA : A ≤ G.intCycleLattice := by rw [← hL]; exact le_sup_left
  have hB : B ≤ G.intCycleLattice := by rw [← hL]; exact le_sup_right
  have hsa (x : E → ℤ) (hx : x ∈ A) (e : E) (he : e ∉ S) : x e = 0 := by
    by_contra hn
    exact he ⟨x, hx, hn⟩
  have hsb (y : E → ℤ) (hy : y ∈ B) (e : E) (he : e ∈ S) : y e = 0 := by
    obtain ⟨x, hx, hn⟩ := he
    exact (cycle_factors_disjoint_coordinates G A B hL ho x y hx hy e).resolve_left hn
  refine ⟨S, ?_, ?_, ?_⟩
  · by_contra hn
    apply ha
    apply le_antisymm _ bot_le
    intro x hx
    apply (Submodule.mem_bot ℤ).mpr
    funext e
    exact hsa x hx e (fun he => hn ⟨e, he⟩)
  · by_contra hn
    apply hb
    apply le_antisymm _ bot_le
    intro y hy
    apply (Submodule.mem_bot ℤ).mpr
    funext e
    exact hsb y hy e (by by_contra he; exact hn ⟨e, he⟩)
  · intro z hz
    rw [← hL] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    have heq : restrictVector S (x + y) = x := by
      funext e
      by_cases he : e ∈ S
      · simp [restrictVector, Set.indicator, he, hsb y hy e he]
      · simp [restrictVector, Set.indicator, he, hsa x hx e he]
    rw [heq]
    exact hA hx

end StablePartition

section CutProjectionNontrivial
variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
theorem cut_supportedFactor_ne_bot_of_stable (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (S : Set E)
    (hne : S.Nonempty)
    (hs : ∀ x ∈ G.intCutLattice, restrictVector S x ∈ G.intCutLattice) :
    supportedFactor G.intCutLattice S ≠ ⊥ := by
  classical
  obtain ⟨e, he⟩ := hne
  let x := signedCut G {G.tail e}
  have hx : x ∈ G.intCutLattice := signedCut_mem_intCutLattice G _
  have hm : restrictVector S x ∈ supportedFactor G.intCutLattice S := by
    apply (mem_supportedFactor _ _ _).mpr
    exact ⟨hs x hx, fun f hf => by simp [restrictVector, Set.indicator, hf]⟩
  intro hb
  rw [hb] at hm
  have hz := (Submodule.mem_bot ℤ).mp hm
  have hze := congrFun hz e
  have hv : restrictVector S x e = 1 := by
    simp [restrictVector, Set.indicator, he, x, signedCut, Ne.symm (hl e)]
  rw [hv] at hze
  norm_num at hze

end CutProjectionNontrivial

section CycleIndecomposability
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem cut_decomposable_of_cycle_stable_partition (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (S : Set E)
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hs : ∀ x ∈ G.intCycleLattice, restrictVector S x ∈ G.intCycleLattice) :
    IsOrthogonallyDecomposable G.intCutLattice := by
  classical
  have hk := restrictVector_cut_of_cycle_stable G S hs
  have hkc : ∀ x ∈ G.intCutLattice, restrictVector Sᶜ x ∈ G.intCutLattice := by
    intro x hx
    have he : restrictVector Sᶜ x = x - restrictVector S x := by
      funext e
      by_cases h : e ∈ S <;> simp [restrictVector, Set.indicator, h]
    rw [he]
    exact G.intCutLattice.sub_mem hx (hk x hx)
  exact ⟨supportedFactor G.intCutLattice S, supportedFactor G.intCutLattice Sᶜ,
    cut_supportedFactor_ne_bot_of_stable G hl S hS hk,
    cut_supportedFactor_ne_bot_of_stable G hl Sᶜ hSc hkc,
    supportedFactors_sup_of_stable _ S hk,
    supportedFactors_compl_orthogonal _ S⟩

omit [DecidableEq E] [Fintype V] in
theorem F5_cycle_indecomposable_of_nonseparable [Finite V] (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hn : IsNonseparable G hl) :
    IsOrthogonallyIndecomposable G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  intro hd
  obtain ⟨S, hS, hSc, hs⟩ := cycle_decomposition_exists_stable_partition G hd
  exact F4_cut_indecomposable_of_nonseparable G hl hc hn
    (cut_decomposable_of_cycle_stable_partition G hl S hS hSc hs)

omit [DecidableEq E] [Fintype V] in
theorem F5_nonseparable_iff_cycle_indecomposable [Finite V] (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hd : ∀ v : V, 2 ≤ restrictedDegree G Finset.univ v) :
    IsNonseparable G hl ↔ IsOrthogonallyIndecomposable G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  constructor
  · exact F5_cycle_indecomposable_of_nonseparable G hl hc
  · intro hn b hb
    exact hn (F2_cycle_decomposable_of_cutVertex G hl hd b hb)

end CycleIndecomposability

section HistoricalDegreeCondition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- No vertex has degree one in the indexed network. -/
def NoPendantVertices (G : Network V E) : Prop :=
  ∀ v : V, indexedDegree G v ≠ 1

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem connected_incident_of_nonempty_edges (G : Network V E)
    (hc : ∀ u v : V, G.Reaches u v) (he : Nonempty E) (v : V) :
    ∃ e : E, G.tail e = v ∨ G.head e = v := by
  classical
  obtain ⟨e⟩ := he
  by_contra hn
  have hreach (w : V) (hr : G.Reaches v w) : v = w := by
    induction hr with
    | refl => rfl
    | tail _ ha ih =>
      subst_vars
      rcases ha with ⟨f, hf, _⟩ | ⟨f, _, hf⟩
      · exact False.elim (hn ⟨f, Or.inl hf⟩)
      · exact False.elim (hn ⟨f, Or.inr hf⟩)
  exact hn ⟨e, Or.inl (hreach (G.tail e) (hc v (G.tail e))).symm⟩

end HistoricalDegreeCondition

section HistoricalBoundaryCases
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype V] in
theorem minDegree_of_connected_noPendant [Finite V] (G : Network V E)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) (he : Nonempty E) :
    ∀ v : V, 2 ≤ restrictedDegree G Finset.univ v := by
  classical
  let := Fintype.ofFinite V
  intro v
  obtain ⟨e, he⟩ := connected_incident_of_nonempty_edges G hc he v
  have hv : v ∈ incidentVerticesFinset G Finset.univ :=
    (mem_incidentVerticesFinset G Finset.univ v).mpr ⟨e, Finset.mem_univ e, he⟩
  have hpos := restrictedDegree_pos_of_incident G Finset.univ v hv
  have heq := restrictedDegree_full_eq_indexedDegree G v
  have hn := hp v
  omega

omit [DecidableEq E] in
theorem lattices_eq_bot_of_isEmpty_edges (G : Network V E) [IsEmpty E] :
    G.intCycleLattice = ⊥ ∧ G.intCutLattice = ⊥ := by
  have hz (x : E → ℤ) : x = 0 := by
    funext e
    exact isEmptyElim e
  constructor <;> apply le_antisymm _ bot_le <;> intro x hx <;>
    exact (Submodule.mem_bot ℤ).mpr (hz x)

end HistoricalBoundaryCases

section HistoricalEquivalences
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem nonempty_edges_of_cutVertex (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (b : V) (hb : IsCutVertex G hl b) : Nonempty E := by
  classical
  obtain ⟨S, _, u, v, hu, _, _, _⟩ := cutVertex_exists_partition G hl b hb
  by_contra hn
  have hr := hc u b
  have hreach (w : V) (hw : G.Reaches u w) : u = w := by
    induction hw with
    | refl => rfl
    | tail _ ha _ =>
      rcases ha with ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> exact False.elim (hn ⟨e⟩)
  exact hu (hreach b hr)

omit [DecidableEq E] in
theorem F4_historical_nonseparable_iff_cut_indecomposable (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v) :
    IsNonseparable G hl ↔ IsOrthogonallyIndecomposable G.intCutLattice := by
  constructor
  · exact F4_cut_indecomposable_of_nonseparable G hl hc
  · intro hn b hb
    have he := nonempty_edges_of_cutVertex G hl hc b hb
    exact hn (F2_cut_decomposable_of_cutVertex G hl (connected_incident_of_nonempty_edges G hc he)
        b hb)

omit [DecidableEq E] [Fintype V] in
theorem F5_historical_nonseparable_iff_cycle_indecomposable [Finite V] (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) :
    IsNonseparable G hl ↔ IsOrthogonallyIndecomposable G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  constructor
  · exact F5_cycle_indecomposable_of_nonseparable G hl hc
  · intro hn b hb
    have he := nonempty_edges_of_cutVertex G hl hc b hb
    exact hn (F2_cycle_decomposable_of_cutVertex G hl (minDegree_of_connected_noPendant G hc hp
        he) b hb)

end HistoricalEquivalences

section GraphicMatroidConnectivity
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every nontrivial bipartition of the edge set is crossed by the support of a signed circuit. -/
def HasNoCircuitSeparatingPartition (G : Network V E) : Prop :=
  ¬ ∃ S : Set E, S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∀ C : Finset E, IsCircuit G C →
      (↑C : Set E) ⊆ S ∨ (↑C : Set E) ⊆ Sᶜ

omit [Fintype V] in
theorem circuits_confined_of_stable_projection [Finite V] (G : Network V E)
    (S : Set E)
    (hs : ∀ x ∈ G.intCycleLattice, restrictVector S x ∈ G.intCycleLattice)
    (C : Finset E) (hC : IsCircuit G C) :
    (↑C : Set E) ⊆ S ∨ (↑C : Set E) ⊆ Sᶜ := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨e, he⟩ := D1_circuit_nonempty G hC
  obtain ⟨u, hu, _, hsup⟩ := D3_exists_signed_circuit G hC he
  have hm := hs u hu.1
  by_cases hz : restrictVector S u = 0
  · right
    intro f hf
    change f ∉ S
    intro hfs
    have hh := congrFun hz f
    have hn := (hsup f).mpr hf
    apply hn
    simpa [restrictVector, Set.indicator, hfs] using hh
  · left
    have hsub : ∀ f ∉ C, restrictVector S u f = 0 := by
      intro f hf
      have huf : u f = 0 := by
        by_contra hn
        exact hf ((hsup f).mp hn)
      simp [restrictVector, Set.indicator, huf]
    have hmin := D3_circuit_support_minimal G hC _ hm hz hsub
    intro f hf
    by_contra hn
    exact (hmin f).mpr hf (by simp [restrictVector, Set.indicator, hn])

omit [Fintype V] [Fintype E] in
/-- The absence of a nontrivial circuit-separating partition is vacuous on an empty edge set. -/
theorem noCircuitSeparatingPartition_of_isEmpty (G : Network V E)
    [IsEmpty E] : HasNoCircuitSeparatingPartition G := by
  rintro ⟨S, ⟨e, _⟩, _, _⟩
  exact isEmptyElim e

end GraphicMatroidConnectivity

section MatroidProjectionConverse
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem stable_projection_of_circuits_confined [Finite V] (G : Network V E)
    (S : Set E)
    (hs : ∀ C : Finset E, IsCircuit G C →
      (↑C : Set E) ⊆ S ∨ (↑C : Set E) ⊆ Sᶜ)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) :
    restrictVector S x ∈ G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨ys, hsum, hy⟩ := D5_conformal_circuit_decomposition G x hx
  have hu (u : E → ℤ) (hc : IsSignedCircuit G u) :
      restrictVector S u ∈ G.intCycleLattice := by
    obtain ⟨hm, _, C, hC, hsup⟩ := hc
    rcases hs C hC with hleft | hright
    · have he : restrictVector S u = u := by
        funext e
        by_cases he : e ∈ S
        · simp [restrictVector, Set.indicator, he]
        · have hz : u e = 0 := by
            by_contra hn
            exact he (hleft ((hsup e).mp hn))
          simp [restrictVector, Set.indicator, he, hz]
      rw [he]
      exact hm
    · have he : restrictVector S u = 0 := by
        funext e
        by_cases he : e ∈ S
        · have hz : u e = 0 := by
            by_contra hn
            exact (hright ((hsup e).mp hn)) he
          simp [restrictVector, Set.indicator, he, hz]
        · simp [restrictVector, Set.indicator, he]
      rw [he]
      exact G.intCycleLattice.zero_mem
  have hlist (zs : List (E → ℤ))
      (hz : ∀ u ∈ zs, IsSignedCircuit G u) :
      restrictVector S zs.sum ∈ G.intCycleLattice := by
    induction zs with
    | nil =>
      have hz0 : restrictVector S (0 : E → ℤ) = 0 := by
        funext e
        by_cases he : e ∈ S <;> simp [restrictVector, Set.indicator, he]
      rw [List.sum_nil, hz0]
      exact G.intCycleLattice.zero_mem
    | cons u us ih =>
      rw [List.sum_cons, restrictVector_add]
      exact G.intCycleLattice.add_mem (hu u (hz u (by simp)))
        (ih (fun v hv => hz v (List.mem_cons_of_mem u hv)))
  rw [← hsum]
  exact hlist ys (fun u hu => (hy u hu).2.1)

end MatroidProjectionConverse

section MatroidConnectivityConclusion
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem F6_noCircuitSeparatingPartition_iff_nonseparable [Finite V] (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) :
    HasNoCircuitSeparatingPartition G ↔ IsNonseparable G hl := by
  let := Fintype.ofFinite V
  constructor
  · intro hm b hb
    have he := nonempty_edges_of_cutVertex G hl hc b hb
    have hd := F2_cycle_decomposable_of_cutVertex G hl
      (minDegree_of_connected_noPendant G hc hp he) b hb
    obtain ⟨S, hS, hSc, hs⟩ := cycle_decomposition_exists_stable_partition G hd
    exact hm ⟨S, hS, hSc, circuits_confined_of_stable_projection G S hs⟩
  · intro hn hm
    obtain ⟨S, hS, hSc, hs⟩ := hm
    exact F4_cut_indecomposable_of_nonseparable G hl hc hn
      (cut_decomposable_of_cycle_stable_partition G hl S hS hSc
        (stable_projection_of_circuits_confined G S hs))

omit [Fintype V] in
theorem F6_noCircuitSeparatingPartition_iff_cycle_indecomposable [Finite V] (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) :
    HasNoCircuitSeparatingPartition G ↔ IsOrthogonallyIndecomposable G.intCycleLattice := by
  let := Fintype.ofFinite V
  exact (F6_noCircuitSeparatingPartition_iff_nonseparable G hl hc hp).trans
    (F5_historical_nonseparable_iff_cycle_indecomposable G hl hc hp)

theorem F6_noCircuitSeparatingPartition_iff_cut_indecomposable (G : Network V E)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) :
    HasNoCircuitSeparatingPartition G ↔ IsOrthogonallyIndecomposable G.intCutLattice :=
  (F6_noCircuitSeparatingPartition_iff_nonseparable G hl hc hp).trans
    (F4_historical_nonseparable_iff_cut_indecomposable G hl hc)

end MatroidConnectivityConclusion

end Theorie.Reseaux
