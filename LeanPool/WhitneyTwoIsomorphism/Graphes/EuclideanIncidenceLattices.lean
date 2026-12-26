/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.NetworkRelabelling
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.EdgeReorientation
public import LeanPool.WhitneyTwoIsomorphism.Graphes.IntegerIncidenceLattices
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GroundedIncidenceLattices
public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceDuality
public import LeanPool.WhitneyTwoIsomorphism.Fondations.EuclideanIntegralLattices

/-! # Euclidean Incidence Lattices -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

noncomputable section

namespace Theorie.Reseaux

open scoped BigOperators Matrix

section NetworkRealization

open Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Euclidean realization of the historical integral cycle lattice. -/
def euclideanCycleLattice (G : Network V E) :
    Submodule ℤ (EuclideanSpace ℝ E) :=
  euclideanLattice G.intCycleLattice

/-- Euclidean realization of the historical integral cut lattice. -/
def euclideanCutLattice (G : Network V E) :
    Submodule ℤ (EuclideanSpace ℝ E) :=
  euclideanLattice G.intCutLattice

/-- The real linear span of the integer cycle lattice. -/
def euclideanCycleSpan (G : Network V E) :
    Submodule ℝ (EuclideanSpace ℝ E) :=
  euclideanSpan G.intCycleLattice

/-- The real linear span of the integer cut lattice. -/
def euclideanCutSpan (G : Network V E) :
    Submodule ℝ (EuclideanSpace ℝ E) :=
  euclideanSpan G.intCutLattice

end NetworkRealization

section IntegralSaturation

open Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
/-- Integral cycle vectors are exactly the integral points of the real cycle space. -/
theorem intCycleLattice_iff_realCycle (G : Network V E) (x : E → ℤ) :
    x ∈ G.intCycleLattice ↔
      (fun e => (x e : ℝ)) ∈ G.cycleSpace ℝ := by
  change G.incidence ℤ *ᵥ x = 0 ↔
    G.incidence ℝ *ᵥ (fun e => (x e : ℝ)) = 0
  have hmap (v : V) (e : E) :
      ((G.incidence ℤ v e : ℤ) : ℝ) = G.incidence ℝ v e :=
    G.incidence_map (Int.castRingHom ℝ) v e
  have hcast (v : V) :
      (((G.incidence ℤ *ᵥ x) v : ℤ) : ℝ) =
        (G.incidence ℝ *ᵥ (fun e => (x e : ℝ))) v := by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hmap]
  constructor
  · intro h
    funext v
    rw [← hcast, h]
    simp
  · intro h
    funext v
    have hv := hcast v
    rw [h] at hv
    change (((G.incidence ℤ *ᵥ x) v : ℤ) : ℝ) = 0 at hv
    exact_mod_cast hv

omit [Fintype E] in
theorem componentCutSaturation {V E : Type*} [Finite E] [Fintype V]
    (G : Network V E) (j : E → ℤ)
    (hj : (fun e => (j e : ℝ)) ∈ G.cutSpace ℝ) :
    j ∈ G.intCutLattice := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨p,hp⟩ := hj
  change (G.incidence ℝ)ᵀ *ᵥ p = (fun e => (j e : ℝ)) at hp
  rw [G.transpose_incidence_current] at hp
  have hs (c : G.connectivityGraph.ConnectedComponent) :
      ∃ v : V, G.connectivityGraph.connectedComponentMk v = c := by
    refine SimpleGraph.ConnectedComponent.ind (G := G.connectivityGraph) ?_ c
    intro v
    exact ⟨v,rfl⟩
  let r := fun c => Classical.choose (hs c)
  have hr (v : V) : G.Reaches v (r (G.connectivityGraph.connectedComponentMk v)) := by
    apply (G.connectivityGraph_reachable _ _).mp
    apply SimpleGraph.ConnectedComponent.exact
    exact (Classical.choose_spec (hs (G.connectivityGraph.connectedComponentMk v))).symm
  let q : V → ℝ := fun v => p v - p (r (G.connectivityGraph.connectedComponentMk v))
  have hc : G.current q = fun e => (j e : ℝ) := by
    funext e
    have he : G.connectivityGraph.connectedComponentMk (G.tail e) =
        G.connectivityGraph.connectedComponentMk (G.head e) :=
    SimpleGraph.ConnectedComponent.sound ((G.connectivityGraph_reachable _ _).mpr
      (Relation.ReflTransGen.single (Or.inl ⟨e,rfl,rfl⟩)))
    change q (G.tail e) - q (G.head e) = _
    have hh := congrFun hp e
    change p (G.tail e) - p (G.head e) = _ at hh
    simp only [q,he]
    linarith
  have hq : ClearsDenominators 1 q := by
    intro v
    apply G.clearsPotential_of_reaches 1 q (fun e => ⟨j e,by simp [hc]⟩) (hr v)
    refine ⟨0,?_⟩
    have hh : G.connectivityGraph.connectedComponentMk (r
        (G.connectivityGraph.connectedComponentMk v)) = G.connectivityGraph.connectedComponentMk v
        := Classical.choose_spec (hs _)
    simp only [Int.cast_zero, q, hh, sub_self, mul_zero]
  obtain ⟨z,hz⟩ := (clearsDenominators_iff_exists_vector 1 q).mp hq
  have hqz (v : V) : q v = (z v : ℝ) := by simpa using hz v
  refine ⟨z,?_⟩
  change (G.incidence ℤ)ᵀ *ᵥ z = j
  funext e
  rw [G.transpose_incidence_mulVec]
  have hh := congrFun hc e
  change q (G.tail e) - q (G.head e) = (j e : ℝ) at hh
  simp only [hqz] at hh
  exact_mod_cast hh

omit [Fintype E] in
/-- Integral cut vectors are exactly the integral points of the real cut space. -/
theorem intCutLattice_iff_realCut [Finite E] (G : Network V E) (x : E → ℤ) :
    x ∈ G.intCutLattice ↔
      (fun e => (x e : ℝ)) ∈ G.cutSpace ℝ := by
  let := Fintype.ofFinite E
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun v => (p v : ℝ), ?_⟩
    change (G.incidence ℝ)ᵀ *ᵥ (fun v => (p v : ℝ)) = _
    change (G.incidence ℤ)ᵀ *ᵥ p = x at hp
    funext e
    have he := congrArg (fun z : ℤ => (z : ℝ)) (congrFun hp e)
    have hmap (v : V) :
        ((G.incidence ℤ v e : ℤ) : ℝ) = G.incidence ℝ v e :=
      G.incidence_map (Int.castRingHom ℝ) v e
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Int.cast_sum, Int.cast_mul, hmap] using he
  · exact componentCutSaturation G x

end IntegralSaturation

section EuclideanSaturation

open Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem integralEmbedding_mem_cycleLattice_iff (G : Network V E)
    (x : E → ℤ) :
    integralEmbedding x ∈ euclideanCycleLattice G ↔
      (fun e => (x e : ℝ)) ∈ G.cycleSpace ℝ := by
  rw [euclideanCycleLattice, mem_euclideanLattice_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    have h := integralEmbedding_injective he
    subst y
    exact (intCycleLattice_iff_realCycle G x).mp hy
  · intro hx
    exact ⟨x, (intCycleLattice_iff_realCycle G x).mpr hx, rfl⟩

omit [Fintype E] in
theorem integralEmbedding_mem_cutLattice_iff [Finite E] (G : Network V E)
    (x : E → ℤ) :
    integralEmbedding x ∈ euclideanCutLattice G ↔
      (fun e => (x e : ℝ)) ∈ G.cutSpace ℝ := by
  let := Fintype.ofFinite E
  rw [euclideanCutLattice, mem_euclideanLattice_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    have h := integralEmbedding_injective he
    subst y
    exact (intCutLattice_iff_realCut G x).mp hy
  · intro hx
    exact ⟨x, (intCutLattice_iff_realCut G x).mpr hx, rfl⟩

theorem euclideanLattices_orthogonal (G : Network V E)
    (x y : EuclideanSpace ℝ E)
    (hx : x ∈ euclideanCutLattice G)
    (hy : y ∈ euclideanCycleLattice G) :
    inner ℝ x y = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_euclideanLattice_iff G.intCutLattice x).mp hx
  obtain ⟨c, hc, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice y).mp hy
  have haR := (intCutLattice_iff_realCut G a).mp ha
  have hcR := (intCycleLattice_iff_realCycle G c).mp hc
  have h := G.cutSpace_orthogonal_cycleSpace _ _ haR hcR
  rw [PiLp.inner_apply]
  simpa [integralEmbedding_apply, mul_comm] using h

end EuclideanSaturation
section RealSpaceIdentification

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Real coordinate equivalence of the Euclidean edge space. -/
def realEdgeCoordinates : EuclideanSpace ℝ E ≃ₗ[ℝ] (E → ℝ) :=
  (EuclideanSpace.equiv E ℝ).toLinearEquiv

omit [Fintype E] in
theorem realEdgeCoordinates_integralEmbedding (x : E → ℤ) :
    realEdgeCoordinates (integralEmbedding x) = fun e => (x e : ℝ) := rfl

/-- Historical real cycle space transported to the Euclidean edge space. -/
def historicalEuclideanCycleSpace (G : Network V E) :
    Submodule ℝ (EuclideanSpace ℝ E) :=
  (G.cycleSpace ℝ).comap realEdgeCoordinates.toLinearMap

/-- Historical real cut space transported to the Euclidean edge space. -/
def historicalEuclideanCutSpace (G : Network V E) :
    Submodule ℝ (EuclideanSpace ℝ E) :=
  (G.cutSpace ℝ).comap realEdgeCoordinates.toLinearMap

omit [Fintype V] in
theorem euclideanCycleSpan_le_historical (G : Network V E) :
    euclideanCycleSpan G ≤ historicalEuclideanCycleSpace G := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx
  change realEdgeCoordinates (integralEmbedding y) ∈ G.cycleSpace ℝ
  rw [realEdgeCoordinates_integralEmbedding]
  exact (intCycleLattice_iff_realCycle G y).mp hy

omit [Fintype E] in
theorem euclideanCutSpan_le_historical [Finite E] (G : Network V E) :
    euclideanCutSpan G ≤ historicalEuclideanCutSpace G := by
  let := Fintype.ofFinite E
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_euclideanLattice_iff G.intCutLattice x).mp hx
  change realEdgeCoordinates (integralEmbedding y) ∈ G.cutSpace ℝ
  rw [realEdgeCoordinates_integralEmbedding]
  exact (intCutLattice_iff_realCut G y).mp hy

end RealSpaceIdentification

section CutSpanIdentification

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
/-- Every integral incidence row belongs to the historical integral cut lattice. -/
theorem incidenceRow_mem_intCutLattice (G : Network V E) (v : V) :
    (fun e => G.incidence ℤ v e) ∈ G.intCutLattice := by
  classical
  refine ⟨Pi.single v 1, ?_⟩
  change (G.incidence ℤ)ᵀ *ᵥ Pi.single v 1 = _
  rw [Matrix.mulVec_single_one]
  rfl

omit [Fintype E] in
/-- The integral cut lattice generates the entire historical real cut space. -/
theorem historicalEuclideanCutSpace_le_span (G : Network V E) :
    historicalEuclideanCutSpace G ≤ euclideanCutSpan G := by
  classical
  intro x hx
  change realEdgeCoordinates x ∈ G.cutSpace ℝ at hx
  obtain ⟨p, hp⟩ := hx
  change (G.incidence ℝ)ᵀ *ᵥ p = realEdgeCoordinates x at hp
  have he : x = ∑ v : V, p v • integralEmbedding (fun e => G.incidence ℤ v e) := by
    apply realEdgeCoordinates.injective
    rw [← hp, map_sum]
    funext e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_smul,
      realEdgeCoordinates_integralEmbedding, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro v _
    have hmap : ((G.incidence ℤ v e : ℤ) : ℝ) = G.incidence ℝ v e :=
      G.incidence_map (Int.castRingHom ℝ) v e
    rw [hmap]
    ring
  rw [he]
  apply Submodule.sum_mem
  intro v _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_, incidenceRow_mem_intCutLattice G v, rfl⟩

omit [Fintype E] in
theorem euclideanCutSpan_eq_historical [Finite E] (G : Network V E) :
    euclideanCutSpan G = historicalEuclideanCutSpace G := by
  let := Fintype.ofFinite E
  exact le_antisymm (euclideanCutSpan_le_historical G)
    (historicalEuclideanCutSpace_le_span G)

end CutSpanIdentification
section CycleRealGeneration

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem correctionLocalLifts {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) :
    ∃ L : V → E → ℤ, ∀ e : E,
      G.incidence ℤ *ᵥ (Pi.single e 1 - (L (G.tail e) - L (G.head e))) = 0 := by
  classical
  let := Fintype.ofFinite V
  have hs (c : G.connectivityGraph.ConnectedComponent) :
      ∃ v : V, G.connectivityGraph.connectedComponentMk v = c := by
    refine SimpleGraph.ConnectedComponent.ind (G := G.connectivityGraph) ?_ c
    intro v
    exact ⟨v,rfl⟩
  let r := fun c => Classical.choose (hs c)
  have hr (v : V) : G.Reaches v (r (G.connectivityGraph.connectedComponentMk v)) := by
    apply (G.connectivityGraph_reachable _ _).mp
    apply SimpleGraph.ConnectedComponent.exact
    exact (Classical.choose_spec (hs (G.connectivityGraph.connectedComponentMk v))).symm
  have hl (v : V) := G.incidence_image_source_difference (hr v)
  choose L hL using hl
  refine ⟨L,?_⟩
  intro e
  have he : G.connectivityGraph.connectedComponentMk (G.tail e) =
      G.connectivityGraph.connectedComponentMk (G.head e) :=
    SimpleGraph.ConnectedComponent.sound ((G.connectivityGraph_reachable _ _).mpr
      (Relation.ReflTransGen.single (Or.inl ⟨e,rfl,rfl⟩)))
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_single_one, hL, hL]
  funext v
  simp only [Pi.sub_apply, Pi.zero_apply, Matrix.col, Matrix.transpose_apply, Network.incidence,
      Matrix.of_apply, he]
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;> simp [ht, hh]
  ring

omit [Fintype V] in
theorem correctionRealCancellation {V E : Type*} [Finite V] [Fintype E]
    (G : Network V E) (x : E → ℝ) (L : V → E → ℤ)
    (hx : G.incidence ℝ *ᵥ x = 0) (f : E) :
    (∑ e : E, x e * ((L (G.tail e) f : ℝ) - (L (G.head e) f : ℝ))) = 0 := by
  classical
  let := Fintype.ofFinite V
  have he (e : E) :
      (L (G.tail e) f : ℝ) - (L (G.head e) f : ℝ) =
        ∑ v : V, G.incidence ℝ v e * (L v f : ℝ) := by
    have h := G.transpose_incidence_mulVec (fun v => (L v f : ℝ)) e
    exact h.symm
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  simp_rw [← mul_assoc, mul_comm (x _) (G.incidence ℝ v _)]
  rw [← Finset.sum_mul]
  have hv := congrFun hx v
  change (∑ e : E, G.incidence ℝ v e * x e) = 0 at hv
  rw [hv, zero_mul]

omit [Fintype V] in
theorem correctionCycleSpan {V E : Type*} [Finite V] [Fintype E]
    (G : Network V E) (x : E → ℝ) (hx : G.incidence ℝ *ᵥ x = 0) :
    ∃ g : E → E → ℤ, (∀ e, G.incidence ℤ *ᵥ g e = 0) ∧
      ∀ f, x f = ∑ e : E, x e * (g e f : ℝ) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨L,hL⟩ := correctionLocalLifts G
  let g : E → E → ℤ := fun e => Pi.single e 1 - (L (G.tail e) - L (G.head e))
  refine ⟨g,hL,?_⟩
  intro f
  have hg (e : E) : (g e f : ℝ) = (if e = f then 1 else 0) -
      ((L (G.tail e) f : ℝ) - (L (G.head e) f : ℝ)) := by
    simp only [g, Pi.sub_apply, Int.cast_sub]
    apply congrArg₂ (fun a b : ℝ => a - b) _ rfl
    by_cases h : e = f
    · subst f
      simp
    · simp [h, Ne.symm h]
  simp_rw [hg]
  have hs : (∑ e : E, x e * ((if e = f then 1 else 0) - ((L (G.tail e) f : ℝ)
      - (L (G.head e) f : ℝ)))) =
      (∑ e : E, x e * (if e = f then 1 else 0)) - ∑ e : E, x e * ((L (G.tail e) f : ℝ)
          - (L (G.head e) f : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hs, correctionRealCancellation G x L hx f, sub_zero]
  simp [mul_ite]

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem historicalEuclideanCycleSpace_le_span [Finite V] (G : Network V E) :
    historicalEuclideanCycleSpace G ≤ euclideanCycleSpan G := by
  classical
  let := Fintype.ofFinite V
  intro x hx
  change realEdgeCoordinates x ∈ G.cycleSpace ℝ at hx
  have hz : G.incidence ℝ *ᵥ realEdgeCoordinates x = 0 := hx
  obtain ⟨g,hg,he⟩ := correctionCycleSpan G (realEdgeCoordinates x) hz
  have h : x = ∑ e : E, realEdgeCoordinates x e • integralEmbedding (g e) := by
    apply realEdgeCoordinates.injective
    rw [map_sum]
    funext f
    simp only [map_smul, realEdgeCoordinates_integralEmbedding, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    exact he f
  rw [h]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨g e, hg e, rfl⟩

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem euclideanCycleSpan_eq_historical [Finite V] (G : Network V E) :
    euclideanCycleSpan G = historicalEuclideanCycleSpace G := by
  let := Fintype.ofFinite V
  exact le_antisymm (euclideanCycleSpan_le_historical G)
    (historicalEuclideanCycleSpace_le_span G)

end CycleRealGeneration

section RealOrthogonality

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem euclideanSpans_orthogonal (G : Network V E) (x y : EuclideanSpace ℝ E)
    (hx : x ∈ euclideanCutSpan G) (hy : y ∈ euclideanCycleSpan G) :
    inner ℝ x y = 0 := by
  rw [euclideanCutSpan_eq_historical G] at hx
  rw [euclideanCycleSpan_eq_historical G] at hy
  change realEdgeCoordinates x ∈ G.cutSpace ℝ at hx
  change realEdgeCoordinates y ∈ G.cycleSpace ℝ at hy
  have h := G.cutSpace_orthogonal_cycleSpace _ _ hx hy
  rw [PiLp.inner_apply]
  simpa [realEdgeCoordinates, mul_comm] using h

end RealOrthogonality

section RealComplementarity

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem euclideanSpans_isCompl (G : Network V E) :
    IsCompl (euclideanCycleSpan G) (euclideanCutSpan G) := by
  rw [euclideanCycleSpan_eq_historical G, euclideanCutSpan_eq_historical G]
  unfold historicalEuclideanCycleSpace historicalEuclideanCutSpace
  have h := G.cycleSpace_isCompl_cutSpace
  constructor
  · rw [disjoint_iff_inf_le, ← Submodule.comap_inf, h.inf_eq_bot]
    intro x hx
    change realEdgeCoordinates x = 0 at hx
    change x = 0
    exact realEdgeCoordinates.injective (by simpa only [map_zero] using hx)
  · let o := (Submodule.orderIsoMapComap (realEdgeCoordinates (E := E))).symm
    have hs := o.map_sup (G.cycleSpace ℝ) (G.cutSpace ℝ)
    rw [h.sup_eq_top, o.map_top] at hs
    rw [codisjoint_iff_le_sup]
    exact le_of_eq hs

end RealComplementarity

section OrientationMetric

open Theorie.Reseaux
variable {V E : Type*}

/-- Reversing selected edge coordinates is an involutive integral linear equivalence. -/
def signedEdgeEquiv (m : E → Bool) : (E → ℤ) ≃ₗ[ℤ] (E → ℤ) where
  toFun x e := if m e then -x e else x e
  invFun x e := if m e then -x e else x e
  left_inv x := by
    funext e
    cases h : m e <;> simp [h]
  right_inv x := by
    funext e
    cases h : m e <;> simp [h]
  map_add' x y := by
    funext e
    cases h : m e <;> simp [h, add_comm]
  map_smul' c x := by
    funext e
    cases h : m e <;> simp [h]

theorem signedEdgeEquiv_apply (m : E → Bool) (x : E → ℤ) (e : E) :
    signedEdgeEquiv m x e = if m e then -x e else x e := rfl

theorem signedEdgeEquiv_involutive (m : E → Bool) (x : E → ℤ) :
    signedEdgeEquiv m (signedEdgeEquiv m x) = x := by
  funext e
  simp only [signedEdgeEquiv_apply]
  cases h : m e <;> simp

theorem signedEdgeEquiv_inner [Fintype E] (m : E → Bool) (x y : E → ℤ) :
    inner ℝ (integralEmbedding (signedEdgeEquiv m x))
      (integralEmbedding (signedEdgeEquiv m y)) =
    inner ℝ (integralEmbedding x) (integralEmbedding y) := by
  rw [integralEmbedding_inner, integralEmbedding_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [signedEdgeEquiv_apply]
  cases h : m e <;> simp

end OrientationMetric

section OrientationTransport

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem signedEdgeEquiv_mem_cycle_iff (G : Network V E)
    (m : E → Bool) (x : E → ℤ) :
    signedEdgeEquiv m x ∈ (G.reorient m).intCycleLattice ↔
      x ∈ G.intCycleLattice := by
  change (G.reorient m).incidence ℤ *ᵥ signedEdgeEquiv m x = 0 ↔
    G.incidence ℤ *ᵥ x = 0
  have he : (G.reorient m).incidence ℤ *ᵥ signedEdgeEquiv m x =
      G.incidence ℤ *ᵥ x := by
    funext v
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro e _
    rw [G.reorient_incidence, signedEdgeEquiv_apply]
    cases h : m e <;> simp
  rw [he]

omit [Fintype E] in
theorem signedEdgeEquiv_mem_cut_iff (G : Network V E)
    (m : E → Bool) (x : E → ℤ) :
    signedEdgeEquiv m x ∈ (G.reorient m).intCutLattice ↔
      x ∈ G.intCutLattice := by
  have he (p : V → ℤ) :
      ((G.reorient m).incidence ℤ)ᵀ *ᵥ p =
        signedEdgeEquiv m ((G.incidence ℤ)ᵀ *ᵥ p) := by
    funext e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      G.reorient_incidence, signedEdgeEquiv_apply]
    cases h : m e <;> simp [Finset.sum_neg_distrib]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply (signedEdgeEquiv m).injective
    change ((G.reorient m).incidence ℤ)ᵀ *ᵥ p = signedEdgeEquiv m x at hp
    exact (he p).symm.trans hp
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    change (G.incidence ℤ)ᵀ *ᵥ p = x at hp
    change ((G.reorient m).incidence ℤ)ᵀ *ᵥ p = signedEdgeEquiv m x
    rw [he, hp]

end OrientationTransport

section EdgeRelabelling

open Theorie.Reseaux
variable {V E F : Type*}

/-- Pullback of integral edge coordinates along a bijection. -/
def edgeRelabelEquiv (a : E ≃ F) : (F → ℤ) ≃ₗ[ℤ] (E → ℤ) where
  toFun x e := x (a e)
  invFun x f := x (a.symm f)
  left_inv x := by
    funext f
    simp
  right_inv x := by
    funext e
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem edgeRelabelEquiv_apply (a : E ≃ F) (x : F → ℤ) (e : E) :
    edgeRelabelEquiv a x e = x (a e) := rfl

theorem edgeRelabelEquiv_inner [Fintype E] [Fintype F]
    (a : E ≃ F) (x y : F → ℤ) :
    inner ℝ (integralEmbedding (edgeRelabelEquiv a x))
      (integralEmbedding (edgeRelabelEquiv a y)) =
    inner ℝ (integralEmbedding x) (integralEmbedding y) := by
  rw [integralEmbedding_inner, integralEmbedding_inner]
  congr 1
  exact Equiv.sum_comp a (fun f => x f * y f)

theorem edgeRelabelEquiv_mem_cycle_iff [Fintype E] [Fintype F]
    (G : Network V F) (a : E ≃ F) (x : F → ℤ) :
    edgeRelabelEquiv a x ∈ (G.reindexEdges a).intCycleLattice ↔
      x ∈ G.intCycleLattice := by
  change (G.reindexEdges a).incidence ℤ *ᵥ edgeRelabelEquiv a x = 0 ↔
    G.incidence ℤ *ᵥ x = 0
  have he : (G.reindexEdges a).incidence ℤ *ᵥ edgeRelabelEquiv a x =
      G.incidence ℤ *ᵥ x := by
    funext v
    simp only [Matrix.mulVec, dotProduct, G.reindexEdges_incidence,
      edgeRelabelEquiv_apply]
    exact Equiv.sum_comp a (fun f => G.incidence ℤ v f * x f)
  rw [he]

theorem edgeRelabelEquiv_mem_cut_iff [Fintype V]
    (G : Network V F) (a : E ≃ F) (x : F → ℤ) :
    edgeRelabelEquiv a x ∈ (G.reindexEdges a).intCutLattice ↔
      x ∈ G.intCutLattice := by
  have he (p : V → ℤ) :
      ((G.reindexEdges a).incidence ℤ)ᵀ *ᵥ p =
        edgeRelabelEquiv a ((G.incidence ℤ)ᵀ *ᵥ p) := by
    funext e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      G.reindexEdges_incidence, edgeRelabelEquiv_apply]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply (edgeRelabelEquiv a).injective
    change ((G.reindexEdges a).incidence ℤ)ᵀ *ᵥ p = edgeRelabelEquiv a x at hp
    exact (he p).symm.trans hp
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    change (G.incidence ℤ)ᵀ *ᵥ p = x at hp
    change ((G.reindexEdges a).incidence ℤ)ᵀ *ᵥ p = edgeRelabelEquiv a x
    rw [he, hp]

end EdgeRelabelling

section VertexRelabelling

open Theorie.Reseaux
variable {V U E : Type*}

/-- Relabelling vertices leaves the integral cycle lattice unchanged. -/
theorem vertexRelabel_cycle_eq [Fintype E]
    (G : Network V E) (a : U ≃ V) :
    (G.reindexVertices a).intCycleLattice = G.intCycleLattice := by
  ext x
  change (G.reindexVertices a).incidence ℤ *ᵥ x = 0 ↔
    G.incidence ℤ *ᵥ x = 0
  have he (u : U) : ((G.reindexVertices a).incidence ℤ *ᵥ x) u =
      (G.incidence ℤ *ᵥ x) (a u) := by
    simp only [Matrix.mulVec, dotProduct, G.reindexVertices_incidence]
  constructor
  · intro h
    funext v
    have hv := congrFun h (a.symm v)
    rw [he, a.apply_symm_apply] at hv
    exact hv
  · intro h
    funext u
    rw [he]
    exact congrFun h (a u)

/-- Relabelling vertices leaves the integral cut lattice unchanged. -/
theorem vertexRelabel_cut_eq [Fintype U] [Fintype V]
    (G : Network V E) (a : U ≃ V) :
    (G.reindexVertices a).intCutLattice = G.intCutLattice := by
  ext x
  have he (p : V → ℤ) :
      ((G.reindexVertices a).incidence ℤ)ᵀ *ᵥ (fun u => p (a u)) =
        (G.incidence ℤ)ᵀ *ᵥ p := by
    funext e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      G.reindexVertices_incidence]
    exact Equiv.sum_comp a (fun v => G.incidence ℤ v e * p v)
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun v => p (a.symm v), ?_⟩
    change ((G.reindexVertices a).incidence ℤ)ᵀ *ᵥ p = x at hp
    change (G.incidence ℤ)ᵀ *ᵥ (fun v => p (a.symm v)) = x
    rw [← he]
    simpa only [a.symm_apply_apply] using hp
  · rintro ⟨p, hp⟩
    refine ⟨fun u => p (a u), ?_⟩
    change (G.incidence ℤ)ᵀ *ᵥ p = x at hp
    change ((G.reindexVertices a).incidence ℤ)ᵀ *ᵥ (fun u => p (a u)) = x
    exact (he p).trans hp

theorem vertexRelabel_euclideanCycle_eq [Fintype E]
    (G : Network V E) (a : U ≃ V) :
    euclideanCycleLattice (G.reindexVertices a) = euclideanCycleLattice G := by
  unfold euclideanCycleLattice
  rw [vertexRelabel_cycle_eq]

theorem vertexRelabel_euclideanCut_eq [Fintype U] [Fintype V]
    (G : Network V E) (a : U ≃ V) :
    euclideanCutLattice (G.reindexVertices a) = euclideanCutLattice G := by
  unfold euclideanCutLattice
  rw [vertexRelabel_cut_eq]

end VertexRelabelling

section MetricLatticeEquivalences

open Theorie.Reseaux
variable {V E F : Type*}

/-- Restrict an integral coordinate equivalence to corresponding submodules. -/
def restrictIntegralEquiv (L : Submodule ℤ (E → ℤ))
    (N : Submodule ℤ (F → ℤ)) (T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ))
    (h : ∀ x, T x ∈ N ↔ x ∈ L) : L ≃ₗ[ℤ] N where
  toFun x := ⟨T x, (h x).mpr x.property⟩
  invFun y := ⟨T.symm y, (h (T.symm y)).mp (by simpa only [T.apply_symm_apply] using y.property)⟩
  left_inv x := by
    apply Subtype.ext
    exact T.symm_apply_apply x
  right_inv y := by
    apply Subtype.ext
    exact T.apply_symm_apply y
  map_add' x y := by
    apply Subtype.ext
    exact T.map_add (x : E → ℤ) (y : E → ℤ)
  map_smul' c x := by
    apply Subtype.ext
    exact T.map_smul c (x : E → ℤ)

theorem restrictIntegralEquiv_apply (L : Submodule ℤ (E → ℤ))
    (N : Submodule ℤ (F → ℤ)) (T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ))
    (h : ∀ x, T x ∈ N ↔ x ∈ L) (x : L) :
    (restrictIntegralEquiv L N T h x : F → ℤ) = T x := rfl

/-- A metric coordinate equivalence restricts to a metric lattice equivalence. -/
theorem restrictIntegralEquiv_inner [Fintype E] [Fintype F]
    (L : Submodule ℤ (E → ℤ)) (N : Submodule ℤ (F → ℤ))
    (T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ)) (h : ∀ x, T x ∈ N ↔ x ∈ L)
    (hm : ∀ x y, inner ℝ (integralEmbedding (T x)) (integralEmbedding (T y)) =
      inner ℝ (integralEmbedding x) (integralEmbedding y)) (x y : L) :
    inner ℝ (integralEmbedding (restrictIntegralEquiv L N T h x : F → ℤ))
      (integralEmbedding (restrictIntegralEquiv L N T h y : F → ℤ)) =
    inner ℝ (integralEmbedding (x : E → ℤ)) (integralEmbedding (y : E → ℤ)) := by
  exact hm x y

/-- Reorientation transports the Euclidean cycle spans by the coordinate sign change. -/
def reorientCycleEquiv [Fintype E] (G : Network V E) (m : E → Bool) :
    G.intCycleLattice ≃ₗ[ℤ] (G.reorient m).intCycleLattice :=
  restrictIntegralEquiv _ _ (signedEdgeEquiv m) (signedEdgeEquiv_mem_cycle_iff G m)

/-- Reorientation transports the Euclidean cut spans by the coordinate sign change. -/
def reorientCutEquiv [Fintype V] (G : Network V E) (m : E → Bool) :
    G.intCutLattice ≃ₗ[ℤ] (G.reorient m).intCutLattice :=
  restrictIntegralEquiv _ _ (signedEdgeEquiv m) (signedEdgeEquiv_mem_cut_iff G m)

/-- An edge relabelling transports the Euclidean cycle spans by permuting coordinates. -/
def reindexEdgesCycleEquiv [Fintype E] [Fintype F]
    (G : Network V F) (a : E ≃ F) :
    G.intCycleLattice ≃ₗ[ℤ] (G.reindexEdges a).intCycleLattice :=
  restrictIntegralEquiv _ _ (edgeRelabelEquiv a) (edgeRelabelEquiv_mem_cycle_iff G a)

/-- An edge relabelling transports the Euclidean cut spans by permuting coordinates. -/
def reindexEdgesCutEquiv [Fintype V] (G : Network V F) (a : E ≃ F) :
    G.intCutLattice ≃ₗ[ℤ] (G.reindexEdges a).intCutLattice :=
  restrictIntegralEquiv _ _ (edgeRelabelEquiv a) (edgeRelabelEquiv_mem_cut_iff G a)

end MetricLatticeEquivalences

section NamedMetricCertificates

open Theorie.Reseaux
variable {V E F : Type*}

theorem reorientCycleEquiv_inner [Fintype E] (G : Network V E)
    (m : E → Bool) (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (reorientCycleEquiv G m x : E → ℤ))
      (integralEmbedding (reorientCycleEquiv G m y : E → ℤ)) =
    inner ℝ (integralEmbedding (x : E → ℤ)) (integralEmbedding (y : E → ℤ)) := by
  exact signedEdgeEquiv_inner m x y

theorem reorientCutEquiv_inner [Fintype V] [Fintype E] (G : Network V E)
    (m : E → Bool) (x y : G.intCutLattice) :
    inner ℝ (integralEmbedding (reorientCutEquiv G m x : E → ℤ))
      (integralEmbedding (reorientCutEquiv G m y : E → ℤ)) =
    inner ℝ (integralEmbedding (x : E → ℤ)) (integralEmbedding (y : E → ℤ)) := by
  exact signedEdgeEquiv_inner m x y

theorem reindexEdgesCycleEquiv_inner [Fintype E] [Fintype F]
    (G : Network V F) (a : E ≃ F) (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (reindexEdgesCycleEquiv G a x : E → ℤ))
      (integralEmbedding (reindexEdgesCycleEquiv G a y : E → ℤ)) =
    inner ℝ (integralEmbedding (x : F → ℤ)) (integralEmbedding (y : F → ℤ)) := by
  exact edgeRelabelEquiv_inner a x y

theorem reindexEdgesCutEquiv_inner [Fintype V] [Fintype E] [Fintype F]
    (G : Network V F) (a : E ≃ F) (x y : G.intCutLattice) :
    inner ℝ (integralEmbedding (reindexEdgesCutEquiv G a x : E → ℤ))
      (integralEmbedding (reindexEdgesCutEquiv G a y : E → ℤ)) =
    inner ℝ (integralEmbedding (x : F → ℤ)) (integralEmbedding (y : F → ℤ)) := by
  exact edgeRelabelEquiv_inner a x y

end NamedMetricCertificates

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Subsingleton V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Every edge of a single-vertex network has zero signed incidence. -/
theorem singleVertex_incidence_eq_zero (G : Network V E) :
    G.incidence ℤ = 0 := by
  ext v e
  have h : G.tail e = G.head e := Subsingleton.elim _ _
  by_cases hv : G.head e = v <;> simp [Network.incidence, h, hv]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The integral cut lattice of a single-vertex network is zero. -/
theorem singleVertex_intCutLattice_eq_bot (G : Network V E) :
    G.intCutLattice = ⊥ := by
  apply le_antisymm
  · rintro x ⟨u, hu⟩
    change (G.incidence ℤ)ᵀ *ᵥ u = x at hu
    rw [singleVertex_incidence_eq_zero G, Matrix.transpose_zero, Matrix.zero_mulVec] at hu
    rw [← hu]
    exact Submodule.zero_mem _
  · exact bot_le

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The integral cycle lattice of a single-vertex network is the full integral edge module. -/
theorem singleVertex_intCycleLattice_eq_top (G : Network V E) :
    G.intCycleLattice = ⊤ := by
  apply le_antisymm le_top
  intro x hx
  change G.incidence ℤ *ᵥ x = 0
  rw [singleVertex_incidence_eq_zero G, Matrix.zero_mulVec]

end
end
end Theorie.Reseaux
