/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126NonnormalFiniteIndexPhysicalLift

/-!
# Continuity for the nonnormal finite-index lift

For an open subgroup the coset space is discrete, so the section is
continuous. No continuity of an arbitrary section on a nondiscrete
quotient is assumed.
-/

@[expose] public section

noncomputable section
namespace C126NonnormalFiniteIndex
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable

section OpenSubgroup
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (K : Subgroup G)

theorem continuous_cocycle (hK : IsOpen (K : Set G)) (q : G ⧸ K) :
    Continuous (fun g : G => cocycle K g q) := by
  let : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
  have hr : Continuous (representative K) := continuous_of_discreteTopology
  have hq : Continuous (fun g : G => g • q) := continuous_id.smul continuous_const
  have hc : Continuous (fun g : G =>
      (representative K (g • q))⁻¹ * g * representative K q) :=
    ((hr.comp hq).inv.mul continuous_id).mul continuous_const
  exact hc.subtype_mk (fun g => cocycle_mem K g q)

variable [K.FiniteIndex] {D : Type} [Fintype D]
/-- The finite left-coset index used in the continuity proof. -/
local instance continuityCosetFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex

omit [K.FiniteIndex] in
theorem continuous_inducedMatrix (hK : IsOpen (K : Set G)) (VD : K →* Matrix.unitaryGroup D ℂ)
    (hVD : Continuous VD) : Continuous (inducedMatrix K VD) := by
  let : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  have hq : Continuous (fun g : G => g • y.1) := continuous_id.smul continuous_const
  have hcell : IsClopen {g : G | x.1 = g • y.1} := by
    simpa only [Set.preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_comm] using
      (isClopen_discrete ({x.1} : Set (G ⧸ K))).preimage hq
  have hm : Continuous (fun g : G => (VD (cocycle K g y.1) : Sq D)) :=
    (continuous_subtype_val.comp hVD).comp (continuous_cocycle K hK y.1)
  have hw : Continuous (fun g : G => (VD (cocycle K g y.1) : Sq D) x.2 y.2) :=
    (continuous_apply y.2).comp ((continuous_apply x.2).comp hm)
  have hcont : Continuous (fun g : G =>
      if x.1 = g • y.1 then (VD (cocycle K g y.1) : Sq D) x.2 y.2 else 0) := by
    apply Continuous.if _ hw continuous_const
    intro g hg
    simp only [hcell.frontier_eq, Set.mem_empty_iff_false] at hg
  apply hcont.congr
  intro g
  by_cases he : x.1 = g • y.1 <;>
    simp [inducedMatrix, monomial, cosetPermutation_apply, he]

/-- The ordinary unitary-valued homomorphism itself is continuous. -/
theorem continuous_inducedRepresentation (hK : IsOpen (K : Set G))
    (VD : K →* Matrix.unitaryGroup D ℂ) (hVD : Continuous VD) :
    Continuous (inducedRepresentation K VD) :=
  (continuous_inducedMatrix K hK VD hVD).subtype_mk
    (fun g => inducedMatrix_unitary K VD g)

omit [K.FiniteIndex] in
theorem continuous_globalAction (hK : IsOpen (K : Set G)) {A : Type} [Fintype A]
    (VD : K →* Matrix.unitaryGroup D ℂ) (hVD : Continuous VD)
    (U : G →* Matrix.unitaryGroup A ℂ) (hU : Continuous U) :
    Continuous (globalAction K VD U) := by
  have hM := continuous_inducedMatrix K hK VD hVD
  have hA : Continuous (fun g : G => (U g : Sq A)) := continuous_subtype_val.comp hU
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  exact ((continuous_apply y.1).comp ((continuous_apply x.1).comp hA)).mul
    ((continuous_apply y.2).comp ((continuous_apply x.2).comp hM))

end OpenSubgroup

section AmbientIdentityComponent
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyConnectedSpace G]

theorem identityComponent_open :
    IsOpen (Subgroup.connectedComponentOfOne G : Set G) :=
  isOpen_connectedComponent

theorem identityComponent_finiteIndex [CompactSpace G] :
    (Subgroup.connectedComponentOfOne G).FiniteIndex := by
  let : Finite (G ⧸ Subgroup.connectedComponentOfOne G) :=
    Subgroup.quotient_finite_of_isOpen _ (identityComponent_open G)
  exact Subgroup.finiteIndex_of_finite_quotient

end AmbientIdentityComponent
end C126NonnormalFiniteIndex

/- Ordinary exact rooted audits for every owned named declaration. -/
