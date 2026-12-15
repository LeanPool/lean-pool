/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualFullRankInformationSufficiency
public import LeanPool.CyclicCompressionKMS.C126ActualG0FullRankPhysicalSufficiency

/-!
Disconnected-group counterpart of the full-rank whole-catalyst information
corollary. The literal H_rho intersect G0 criterion, induced ambient catalyst,
finite Kraus channel, actual output and exact target/return guarantees all
come from the same corrected physical finite-index protocol. The target-only
actual Eq.(22) estimate adds arbitrarily small mutual information without a
coset factor or any constraint on the growing whole catalyst dimension.
-/

@[expose] public section

noncomputable section
namespace C126ActualG0FullRankInformationSufficiency

open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126CompactOrbitAccuracyDraft C126HaarOrbitDataDraft
open C126ActualFullStabilizerCyclicFamilyDraft
open C126FullStabilizerFiniteIndexInputDraft
open C126ActualG0FiniteIndexCyclicBindingDraft
open C126ActualSeedMeanInvariantSpace
open C126ContinuousCyclicCorrelation C126ContinuousWholeCatalystSeparability
open C126QuantumEntropy C126QuantumConditionalAFW
open C126ActualFullRankInformationSufficiency
open scoped Matrix MatrixOrder ComplexOrder Topology Kronecker
attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [LocallyConnectedSpace G] [Fintype T]
variable {d : ℕ}
local notation "K₀" => Subgroup.connectedComponentOfOne G

local instance identityComponentCompact : CompactSpace K₀ :=
  C126ActualG0FullRankPhysicalSufficiency.identityComponentCompact
/-- The Borel measurable structure on the identity component reused for the information estimates.
-/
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

local notation "U₀" => restrictedRep K₀ US hUS
local notation "V₀" => restrictedRep K₀ UT hUT

omit [T2Space G] in
/-- Arbitrarily small distance and actual mutual information for the SAME
actual ambient finite-Kraus CPTP/covariant protocol, with fixed full-rank exact
emitted sigma, exact ENTIRE catalyst return and finite separable joint output.
The source may be nonfaithful. The criterion retains the full intersection
H_rho with G0. This proves sufficiency and makes no all-group iff claim. -/
theorem fullRank_exact_physical_small_mutualInformation (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef)
    (hH : ∀ g : G, g ∈ K₀ →
      conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
      conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (m : ℕ) (ν : Mat T),
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      FullStabilizerInclusion U₀ V₀ ρ ν ∧
      familyMean U₀ V₀ ρ hd hρ (m + 1) ν = σ ∧
      Continuous (ambientCatalystHom US hUS UT hUT m) ∧
      Density (ambientTau US hUS UT hUT ρ ν hd hρ m) ∧
      Complete (ambientKraus US hUS UT hUT ρ ν m) ∧
      (∀ (W : Type) [Fintype W],
        ∀ (Z : Rect (W × (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m))
          (W × (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m))),
          Z.PosSemidef → (amplify (ambientChannel US hUS UT hUT ρ ν m) Z).PosSemidef) ∧
      (∀ X : Rect (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
          (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m),
        Matrix.trace (ambientChannel US hUS UT hUT ρ ν m X) = Matrix.trace X) ∧
      (∀ (g : G) (X : Rect (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
          (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)),
        ambientChannel US hUS UT hUT ρ ν m
          (((US g : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
            (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ)) * X *
            ((US g : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
              (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ))ᴴ) =
          ((UT g : Matrix T T ℂ) ⊗ₖ
            (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ)) *
            ambientChannel US hUS UT hUT ρ ν m X *
              ((UT g : Matrix T T ℂ) ⊗ₖ
                (ambientCatalystHom US hUS UT hUT m g : Matrix _ _ ℂ))ᴴ) ∧
      (∀ X : Rect (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m)
          (Fin d × AmbientCatalyst (G := G) (d := d) (T := T) m),
        ambientChannel US hUS UT hUT ρ ν m X =
          applyKraus (ambientKraus US hUS UT hUT ρ ν m) X) ∧
      ambientChannel US hUS UT hUT ρ ν m
          (Matrix.of ρ ⊗ₖ ambientTau US hUS UT hUT ρ ν hd hρ m) =
        ambientOutput US hUS UT hUT ρ ν hd hρ m ∧
      Density (ambientOutput US hUS UT hUT ρ ν hd hρ m) ∧
      C126NonnormalFiniteIndex.leftMarginal
          (ambientOutput US hUS UT hUT ρ ν hd hρ m) =
        ambientTau US hUS UT hUT ρ ν hd hρ m ∧
      C126NonnormalFiniteIndex.rightMarginal
          (ambientOutput US hUS UT hUT ρ ν hd hρ m) = Matrix.of σ ∧
      Separable (ambientOutput US hUS UT hUT ρ ν hd hρ m) ∧
      distance (ambientOutput US hUS UT hUT ρ ν hd hρ m)
        (Matrix.of σ ⊗ₖ ambientTau US hUS UT hUT ρ ν hd hρ m) < ε ∧
      0 ≤ mutualInformation (ambientOutput US hUS UT hUT ρ ν hd hρ m) ∧
      mutualInformation (ambientOutput US hUS UT hUT ρ ν hd hρ m) < η := by
  obtain ⟨δ, hδ, hδε, hδ1, hδη⟩ :=
    exists_small_target_tolerance (Fintype.card T) ε η hε hη
  obtain ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean, hContinuous,
      hcat, hComplete, hCP, hTP, hCov, hActualMap, hActualOutput,
      hJoint, hReturn, hEmit, hSep, hDistance⟩ :=
    C126ActualG0FullRankPhysicalSufficiency.fullRank_exact_physical_achievability
      US hUS UT hUT ρ hd hρ σ hσ hσfull hH δ hδ
  have hInformation := actual_mutualInformation_le_of_exact_emission
    (ambientOutput US hUS UT hUT ρ ν hd hρ m) σ
    (ambientTau US hUS UT hUT ρ ν hd hρ m)
    hJoint hReturn hEmit δ hDistance.le hδ1
  exact ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean, hContinuous,
    hcat, hComplete, hCP, hTP, hCov, hActualMap, hActualOutput,
    hJoint, hReturn, hEmit, hSep, hDistance.trans_le hδε,
    hInformation.1, hInformation.2.trans_lt hδη⟩

end C126ActualG0FullRankInformationSufficiency
