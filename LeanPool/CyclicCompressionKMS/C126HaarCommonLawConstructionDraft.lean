/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126HaarCovarianceDraft

/-!
# Haar channel and its common law

The inputs are a finite POVM and finite orbit choices. The channel, common
law, covariance, and physicality follow from these inputs. Tomography and
accuracy are outside this construction's scope.
-/

@[expose] public section

noncomputable section
namespace C126HaarCommonLawConstructionDraft
open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ChoiKrausRealization
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft C126WeightedCommonLawDraft
open C126HaarCovarianceDraft C126TypedCyclicActualCovariance
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable {A T Y : Type} [Fintype A] [Fintype T] [Fintype Y]
  [DecidableEq A] [DecidableEq T]
  [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
  (ρ : Mat A) (σ : Mat T) (h : Y → G)
  (hE : ∀ z, (E₀ z).PosSemidef) (hSum : ∑ z, E₀ z = 1)
  (hρ : Density (Matrix.of ρ)) (hσ : Density (Matrix.of σ))

omit [T2Space G] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
include hE hSum hσ in
theorem haarChannel_amplified_density {W : Type} [Fintype W]
    (M : ℕ) (Z : Rect (W × A) (W × A)) (hZ : Density Z) :
    Density (amplify
      (fun X => Matrix.of (haarChannel U V E₀ σ h M (Matrix.of.symm X))) Z) := by
  exact choiLinear_amplified_density
    (integratedChoi normalizedHaar (effect U E₀) (targets V σ h M))
    (integratedChoi_posSemidef normalizedHaar _ _
      (fun z i j => (effect_continuous U E₀ z).matrix_elem i j)
      (targets_continuous V σ h M) (effect_posSemidef U E₀ hE)
      (targets_density V σ h hσ M))
    (integratedChoi_partialTrace normalizedHaar _ _
      (fun z i j => (effect_continuous U E₀ z).matrix_elem i j)
      (targets_continuous V σ h M) (effect_complete U E₀ hSum)
      (targets_density V σ h hσ M)) Z hZ

omit [T2Space G] in
include h hE hSum hρ hσ in
/-- ONE law, ONE continuous density family, finite Kraus and an actual
all-input covariant channel for EVERY output-copy number. No error limit is
claimed here. The legitimate finite POVM/orbit-choice inputs still require
the separately identified IC measurement/statistics/stabilizer joins. -/
theorem exists_haar_common_law :
    ∃ (μ : Measure (G × Y)) (ϑ : G × Y → Mat T)
      (F : (M : ℕ) → Mat A →ₗ[ℂ] Mat (Basis T M))
      (K : (M : ℕ) → (Basis T M × A) → Rect (Basis T M) A),
      IsProbabilityMeasure μ ∧
      (∀ a b, Continuous (fun q => ϑ q a b)) ∧
      (∀ q, Density (Matrix.of (ϑ q))) ∧
      (∀ M, Represents (K M) (F M) ∧ Complete (K M) ∧
        (∀ g X, F M (ad (Matrix.of.symm (U.matrix g)) X) =
          ad (power (Matrix.of.symm (V.matrix g)) M) (F M X)) ∧
        F M ρ = entrywiseIntegral μ (fun q => power (ϑ q) M)) := by
  refine ⟨commonLaw U E₀ ρ hE hρ, commonTheta V σ h,
    haarChannel U V E₀ σ h,
    (fun M => choiKraus (integratedChoi normalizedHaar
      (effect U E₀) (targets V σ h M))),
    commonLaw_probability U E₀ ρ hE hSum hρ,
    commonTheta_continuous V σ h,
    commonTheta_density V σ h hσ, ?_⟩
  intro M
  exact ⟨haarChannel_represents U V E₀ σ h M,
    haarChannel_complete U V E₀ σ h hE hSum hσ M,
    haarChannel_covariant U V E₀ σ h hE hσ M,
    same_common_law U V E₀ ρ σ h hE hSum hρ hσ M⟩

end C126HaarCommonLawConstructionDraft

-- Ordinary audits of every explicit owned declaration and representation field.
