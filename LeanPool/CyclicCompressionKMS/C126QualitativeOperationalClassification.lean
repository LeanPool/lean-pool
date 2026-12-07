/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126OperationalReachability
public import LeanPool.CyclicCompressionKMS.C126ActualG0FullRankInformationSufficiency

/-!
# C126 qualitative operational classification

For compact, locally connected topological groups G and continuous finite-dimensional
unitary representations, approximate actual finite correlated-catalytic
reachability is equivalent to Hρ∩G₀ ⊆ Hσ for every density target. A positive
definite target is exactly reachable under the same criterion. No exact iff
is asserted for rank-deficient targets. The existential catalyst/channel
predicates are unrestricted; the ambient finite-index cyclic family
is used only to witness sufficiency, with exact entire catalyst return.
-/

@[expose] public section

noncomputable section
namespace C126QualitativeOperationalClassification

open Matrix Filter C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126AbstractCPTPKraus C126OperationalReachability
open C126ActualG0FiniteIndexCyclicBindingDraft
open C126ContinuousCyclicCorrelation
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology Kronecker
attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [LocallyConnectedSpace G] [Fintype T]
variable {d : ℕ}
local notation "K₀" => Subgroup.connectedComponentOfOne G

local instance identityComponentCompact : CompactSpace K₀ :=
  C126ActualG0FullRankPhysicalSufficiency.identityComponentCompact
/-- The Borel measurable structure on the identity component used in the reachability
classification. -/
local instance identityComponentMeasurable : MeasurableSpace K₀ :=
  C126ActualG0FullRankPhysicalSufficiency.identityComponentMeasurable
local instance identityComponentBorel : BorelSpace K₀ :=
  C126ActualG0FullRankPhysicalSufficiency.identityComponentBorel
local instance identityComponentFiniteIndex : Subgroup.FiniteIndex K₀ :=
  C126ActualG0FullRankPhysicalSufficiency.identityComponentFiniteIndex
attribute [local instance] C126ActualG0FiniteIndexCyclicBindingDraft.identityCosetFintype

variable (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
include hUS hUT hd hρ

omit [T2Space G] in
/-- The accepted actual finite-index family is one legal witness to the
UNRESTRICTED reachability predicate, with its literal emitted marginal.
Its complete positivity includes every reference and every unequal block. -/
theorem ambient_protocol_exact_reachable (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (m : ℕ) :
    ExactReachable US UT (Matrix.of ρ)
      (C126NonnormalFiniteIndex.rightMarginal
        (ambientOutput US hUS UT hUT ρ σ hd hρ m)) := by
  refine ⟨AmbientCatalyst (G := G) (d := d) (T := T) m,
    inferInstance, inferInstance, ambientCatalystHom US hUS UT hUT m,
    ambientCatalystHom_continuous US hUS UT hUT m,
    ambientTau US hUS UT hUT ρ σ hd hρ m,
    ambientTau_density US hUS UT hUT ρ σ hd hρ hσ m,
    ambientChannel US hUS UT hUT ρ σ m, ?_, ?_, ?_, ?_, rfl⟩
  · intro W _ Z hZ
    exact amplify_applyKraus_posSemidef
      (ambientKraus US hUS UT hUT ρ σ m) Z hZ
  · intro X
    exact applyKraus_trace _ (ambientKraus_complete US hUS UT hUT ρ σ hd hσ m) X
  · exact ambientChannel_covariant US hUS UT hUT ρ σ hd hσ m
  · exact ambient_whole_return US hUS UT hUT ρ σ hd hρ hσ m

omit [T2Space G] in
/-- Actual approximate sufficiency for arbitrary density targets, including
rank-deficient targets. The changing finite catalyst is not a fixed-dimension
limit, and the error is the actual emitted trace distance. -/
theorem approximate_sufficient (σ : Mat T) (hσ : Density (Matrix.of σ))
    (hH : IdentityCriterion US UT (Matrix.of ρ) (Matrix.of σ)) :
    ApproxReachable US UT (Matrix.of ρ) (Matrix.of σ) := by
  intro ε hε
  have hc := (ambient_errors_tendsto_zero US hUS UT hUT ρ σ hd hρ hσ hH).2.2
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hc).2 ε hε).exists
  refine ⟨C126NonnormalFiniteIndex.rightMarginal
    (ambientOutput US hUS UT hUT ρ σ hd hρ m), ?_,
    ambient_protocol_exact_reachable US hUS UT hUT ρ hd hρ σ hσ m, hm⟩
  exact C126ActualDRE1Eq22Draft.emitted_density _
    (ambientOutput_density US hUS UT hUT ρ σ hd hρ hσ m)

omit [T2Space G] in
/-- Arbitrary-target approximate operational iff, for the actual connected
component G₀ and the entire intersection Hρ∩G₀. This is a classification of
arbitrary legal finite protocols, not only the constructed sufficient family. -/
theorem approximate_reachable_iff (σ : Mat T) (hσ : Density (Matrix.of σ)) :
    ApproxReachable US UT (Matrix.of ρ) (Matrix.of σ) ↔
      IdentityCriterion US UT (Matrix.of ρ) (Matrix.of σ) := by
  constructor
  · exact approximate_necessary US hUS UT hUT (Matrix.of ρ) hρ (Matrix.of σ) hσ
  · exact approximate_sufficient US hUS UT hUT ρ hd hρ σ hσ

omit [T2Space G] in
/-- Full-rank exact sufficiency is taken directly from the SAME accepted
physical exact-target protocol that also permits arbitrarily small
correlation distance and mutual information with finite separable output. -/
theorem positiveDefinite_exact_sufficient (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef)
    (hH : IdentityCriterion US UT (Matrix.of ρ) (Matrix.of σ)) :
    ExactReachable US UT (Matrix.of ρ) (Matrix.of σ) := by
  obtain ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean, hContinuous,
      hcat, hComplete, hCP, hTP, hCov, hActualMap, hActualOutput,
      hJoint, hReturn, hEmit, hSep, hDistance, hInfoNonneg, hInfo⟩ :=
    C126ActualG0FullRankInformationSufficiency.fullRank_exact_physical_small_mutualInformation
      US hUS UT hUT ρ hd hρ σ hσ hσfull hH 1 1 (by norm_num) (by norm_num)
  have hp := ambient_protocol_exact_reachable US hUS UT hUT ρ hd hρ ν hν m
  rw [hEmit] at hp
  exact hp

omit [T2Space G] in
/-- Positive-definite target exact operational iff. There is deliberately
no rank-deficient exact iff theorem: only approximate reachability is
classified for all density targets. -/
theorem positiveDefinite_exact_reachable_iff (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef) :
    ExactReachable US UT (Matrix.of ρ) (Matrix.of σ) ↔
      IdentityCriterion US UT (Matrix.of ρ) (Matrix.of σ) := by
  constructor
  · exact exact_necessary US hUS UT hUT (Matrix.of ρ) hρ (Matrix.of σ)
  · exact positiveDefinite_exact_sufficient US hUS UT hUT ρ hd hρ σ hσ hσfull

end C126QualitativeOperationalClassification
