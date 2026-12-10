/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DenseOpenRefinement
public import LeanPool.TopologyByExample.Theorems.RefinementSequence
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinityProperties
public import LeanPool.TopologyByExample.Theorems.SecondCountable
public import LeanPool.TopologyByExample.Theorems.SeparationVariants
public import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# A nonregular dispersion-point refinement

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample
namespace RefinedErdosInfinity

/-- A convergent countable set with dense complement exists at the dispersion point. -/
theorem exists_deletedSet :
    ∃ K : Set CompleteErdosInfinity, K.Countable ∧ CompleteErdosInfinity.point ∉ K ∧
      CompleteErdosInfinity.point ∈ closure K ∧
      IsClosed (insert CompleteErdosInfinity.point K) ∧ Dense Kᶜ := by
  let : Nontrivial CompleteErdosInfinity :=
    ⟨⟨CompleteErdosInfinity.ofErdos 0, CompleteErdosInfinity.point,
      CompleteErdosInfinity.ofErdos_ne_point 0⟩⟩
  let : ConnectedSpace CompleteErdosInfinity := ⟨inferInstance⟩
  exact exists_refinement_sequence_set CompleteErdosInfinity.point

/-- The countable set whose complement is declared open. -/
def deletedSet : Set CompleteErdosInfinity := exists_deletedSet.choose

/-- The chosen set's convergence and density properties. -/
theorem deletedSet_spec : deletedSet.Countable ∧ CompleteErdosInfinity.point ∉ deletedSet ∧
    CompleteErdosInfinity.point ∈ closure deletedSet ∧
    IsClosed (insert CompleteErdosInfinity.point deletedSet) ∧ Dense deletedSetᶜ :=
  exists_deletedSet.choose_spec

end RefinedErdosInfinity

/-- The complete Erdős dispersion space with the convergent set's complement made open. -/
def RefinedErdosInfinity : Type := CompleteErdosInfinity

namespace RefinedErdosInfinity

/-- The identity equivalence to the original space. -/
def toOriginal : RefinedErdosInfinity ≃ CompleteErdosInfinity := Equiv.refl _

instance : TopologicalSpace RefinedErdosInfinity :=
  induced toOriginal inferInstance ⊓ generateFrom {toOriginal ⁻¹' deletedSetᶜ}

/-- The original dispersion point. -/
def point : RefinedErdosInfinity := toOriginal.symm CompleteErdosInfinity.point

instance : Nonempty RefinedErdosInfinity := ⟨point⟩

/-- The refinement map to the original space is continuous. -/
theorem continuous_toOriginal : Continuous toOriginal :=
  continuous_iff_le_induced.mpr inf_le_left

instance : FunctionallyHausdorffSpace RefinedErdosInfinity :=
  FunctionallyHausdorffSpace.of_injective_continuous toOriginal.injective continuous_toOriginal

instance : PreconnectedSpace RefinedErdosInfinity := by
  change @PreconnectedSpace CompleteErdosInfinity
    (induced id inferInstance ⊓ generateFrom {deletedSetᶜ})
  rw [induced_id]
  exact preconnectedSpace_dense_refinement deletedSet_spec.2.2.2.2

/-- The old limit point prevents regularity of the refined topology. -/
theorem not_regularSpace : ¬ RegularSpace RefinedErdosInfinity := by
  change ¬ @RegularSpace CompleteErdosInfinity
    (induced id inferInstance ⊓ generateFrom {deletedSetᶜ})
  rw [induced_id]
  exact not_regularSpace_open_refinement deletedSet_spec.2.2.2.2 deletedSet_spec.2.1
    (by simpa using deletedSet_spec.2.2.1)

/-- The added open set has no regular open neighbourhood basis at the dispersion point. -/
theorem not_semiregularSpace : ¬ SemiregularSpace RefinedErdosInfinity := by
  change ¬ @SemiregularSpace CompleteErdosInfinity
    (induced id inferInstance ⊓ generateFrom {deletedSetᶜ})
  rw [induced_id]
  exact not_semiregularSpace_open_refinement deletedSet_spec.2.2.2.2 deletedSet_spec.2.1
    (by simpa using deletedSet_spec.2.2.1)

instance : SecondCountableTopology RefinedErdosInfinity :=
  secondCountableTopology_inf
    (secondCountableTopology_induced RefinedErdosInfinity CompleteErdosInfinity toOriginal)
    (@SecondCountableTopology.mk _ (generateFrom _) ⟨_, countable_singleton _, rfl⟩)

instance : HasDispersionPoint RefinedErdosInfinity where
  exists_point := by
    refine ⟨point, isTotallyDisconnected_of_image continuous_toOriginal.continuousOn
      toOriginal.injective ?_⟩
    have hs : toOriginal '' ({point}ᶜ : Set RefinedErdosInfinity) ⊆
        {CompleteErdosInfinity.point}ᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      intro he
      apply hx
      exact toOriginal.injective he
    exact fun S hS hconn =>
      CompleteErdosInfinity.isTotallyDisconnected_compl_point S (hS.trans hs) hconn

instance : MetacompactSpace RefinedErdosInfinity := by
  change @MetacompactSpace CompleteErdosInfinity
    (induced id inferInstance ⊓ generateFrom {deletedSetᶜ})
  rw [induced_id]
  exact metacompactSpace_open_refinement (fun _ => inferInstance)

instance : BaireSpace RefinedErdosInfinity := by
  let : BaireSpace (deletedSetᶜ : Set CompleteErdosInfinity) :=
    deletedSet_spec.1.isGδ_compl.baireSpace_of_dense deletedSet_spec.2.2.2.2
  change @BaireSpace CompleteErdosInfinity
    (induced id inferInstance ⊓ generateFrom {deletedSetᶜ})
  rw [induced_id]
  exact baireSpace_dense_refinement deletedSet_spec.2.2.2.2

/-- The refinement has the same underlying cardinality as the original space. -/
theorem cardinalityContinuum : CardinalityContinuum RefinedErdosInfinity :=
  CompleteErdosInfinity.cardinalityContinuum

/-- Sigma-compactness would pass continuously to the original space. -/
theorem not_sigmaCompactSpace : ¬ SigmaCompactSpace RefinedErdosInfinity := by
  intro h
  let := h
  have hs := isSigmaCompact_univ.image continuous_toOriginal
  rw [Set.image_univ_of_surjective toOriginal.surjective] at hs
  exact CompleteErdosInfinity.not_sigmaCompactSpace (isSigmaCompact_univ_iff.mp hs)

/-- Pseudocompactness would make the original second-countable metric space compact. -/
theorem not_pseudocompactSpace : ¬ PseudocompactSpace RefinedErdosInfinity := by
  intro h
  let := h
  let : PseudocompactSpace CompleteErdosInfinity :=
    PseudocompactSpace.of_surjective continuous_toOriginal toOriginal.surjective
  let : CountablyCompactSpace CompleteErdosInfinity :=
    countablyCompactSpace_of_limitPointCompact
      limitPointCompact_of_normalSpace_of_pseudocompactSpace
  let : CompactSpace CompleteErdosInfinity := LindelofSpace.compactSpace
  exact CompleteErdosInfinity.not_sigmaCompactSpace inferInstance

end RefinedErdosInfinity
end TopologyByExample
