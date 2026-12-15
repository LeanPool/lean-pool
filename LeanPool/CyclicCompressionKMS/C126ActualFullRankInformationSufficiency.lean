/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualFullRankPhysicalSufficiency
public import LeanPool.CyclicCompressionKMS.C126ActualDRE1Eq22Draft

/-!
Full-rank exact achievability with arbitrarily small actual whole-catalyst
mutual information. The corrected physical preparation may change with the
requested tolerance. The entropy estimate is therefore applied separately to
the actual joint density of the SAME constructed protocol, rather than to a
fixed-seed sequence. Only the fixed emitted target dimension enters its AFW
modulus; the entire returned catalyst, with all flags, may grow.

The source may be nonfaithful. Full-rank refers only to the fixed target.
This file proves sufficiency under FULL source-stabilizer inclusion. It does
not assert necessity, a fixed catalyst dimension, robustness to input noise,
or independence between outputs of repeated protocol use.
-/

@[expose] public section

noncomputable section
namespace C126ActualFullRankInformationSufficiency

open Matrix Filter
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ContinuousCyclicCorrelation C126ContinuousWholeCatalystSeparability
open C126ActualSameHaarLawAccuracyDraft C126ActualSeedMeanInvariantSpace
open C126ActualFullStabilizerCyclicFamilyDraft
open C126ActualFullRankPhysicalSufficiency
open C126QuantumEntropy C126QuantumConditionalAFW C126ActualDRE1Eq22Draft
open C126TraceNormCore
open scoped Matrix ComplexOrder MatrixOrder Topology Kronecker

attribute [local instance] Classical.propDecidable

/-- A positive physical tolerance can satisfy both the requested trace-distance
and information bounds. The scalar modulus depends only on the fixed target
cardinality, and this choice places the Eq.(22) tolerance in its literal range. -/
theorem exists_small_target_tolerance (n : ℕ) (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧ conditionalModulus n δ < η := by
  have hnear := (conditionalModulus_tendsto_zero n).eventually (gt_mem_nhds hη)
  obtain ⟨a, ha, hbound⟩ := Metric.eventually_nhds_iff.mp hnear
  let δ : ℝ := min (min ε 1) (a / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδa : δ ≤ a / 2 := min_le_right _ _
  refine ⟨δ, hδ, hδε, hδ1, hbound ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
  linarith only [hδa, ha]

/-- Generic actual Eq.(22), rewritten using the exact emitted target and the
exact ENTIRE returned catalyst. It is valid for each finite catalyst type
separately; no seed or catalyst dimension is held fixed. -/
theorem actual_mutualInformation_le_of_exact_emission
    {T B : Type} [Fintype T] [Fintype B]
    (X : Mat (T × B)) (σ : Mat T) (tau : Mat B)
    (hX : Density (Matrix.of X))
    (hReturn : leftTrace X = tau) (hEmit : rightTrace X = σ)
    (δ : ℝ) (hδ : distance X (tensor σ tau) ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ mutualInformation (Matrix.of X) ∧
    mutualInformation (Matrix.of X) ≤ conditionalModulus (Fintype.card T) δ := by
  have hReturn' := congrArg Matrix.of hReturn
  have hDistance : traceNorm
      (Matrix.of X - Matrix.of (rightTrace (Matrix.of X)) ⊗ₖ Matrix.of tau) / 2 ≤ δ := by
    change distance X (tensor (rightTrace X) tau) ≤ δ
    rw [hEmit]
    exact hδ
  exact actualDRE1Eq22_le_tolerance (Matrix.of X) (Matrix.of tau)
    hX hReturn' δ hDistance hδ1

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

omit [T2Space G] in
/-- For arbitrary positive distance and information tolerances, the SAME actual
finite Kraus/CPTP/covariant cyclic protocol emits the fixed full-rank target
EXACTLY, returns its ENTIRE catalyst EXACTLY, has an actual finite-separable
joint state, lies within the distance tolerance of sigma tensor that catalyst,
and has actual quantum mutual information below the requested tolerance.
The source density need not be faithful; the sufficient condition is FULL
source-stabilizer inclusion, with no claim of an all-group equivalence. -/
theorem fullRank_exact_physical_small_mutualInformation (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef)
    (hfixed : FullStabilizerInclusion U V ρ σ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (m : ℕ) (ν : Mat T),
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      FullStabilizerInclusion U V ρ ν ∧
      familyMean U V ρ hd hρ (m + 1) ν = σ ∧
      Density (Matrix.of (catalystState U V ρ ν hd hρ m)) ∧
      Complete (cyclicKraus U V ρ ν m) ∧
      (∀ (W : Type) [Fintype W],
        ∀ (Z : Rect (W × (Fin d × Catalyst d T m)) (W × (Fin d × Catalyst d T m))),
          Z.PosSemidef → (amplify (cyclicChannel U V ρ ν m) Z).PosSemidef) ∧
      (∀ X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m),
        Matrix.trace (cyclicChannel U V ρ ν m X) = Matrix.trace X) ∧
      (∀ (g : G) (X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m)),
        cyclicChannel U V ρ ν m
            ((U.matrix g ⊗ₖ (catalystRep U V m).matrix g) * X *
              (U.matrix g ⊗ₖ (catalystRep U V m).matrix g)ᴴ) =
          (V.matrix g ⊗ₖ (catalystRep U V m).matrix g) * cyclicChannel U V ρ ν m X *
            (V.matrix g ⊗ₖ (catalystRep U V m).matrix g)ᴴ) ∧
      (∀ X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m),
        cyclicChannel U V ρ ν m X = Matrix.of (cyclicMap U V ρ ν m (Matrix.of.symm X))) ∧
      cyclicChannel U V ρ ν m
          (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U V ρ ν hd hρ m)) =
        Matrix.of (jointOutput U V ρ ν hd hρ m) ∧
      Density (Matrix.of (jointOutput U V ρ ν hd hρ m)) ∧
      leftTrace (jointOutput U V ρ ν hd hρ m) = catalystState U V ρ ν hd hρ m ∧
      rightTrace (jointOutput U V ρ ν hd hρ m) = σ ∧
      Separable (jointOutput U V ρ ν hd hρ m) ∧
      distance (jointOutput U V ρ ν hd hρ m)
        (tensor σ (catalystState U V ρ ν hd hρ m)) < ε ∧
      0 ≤ mutualInformation (Matrix.of (jointOutput U V ρ ν hd hρ m)) ∧
      mutualInformation (Matrix.of (jointOutput U V ρ ν hd hρ m)) < η := by
  obtain ⟨δ, hδ, hδε, hδ1, hδη⟩ :=
    exists_small_target_tolerance (Fintype.card T) ε η hε hη
  obtain ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean,
      hcat, hComplete, hCP, hTP, hCov, hActualMap, hActualOutput,
      hJoint, hReturn, hEmit, hSep, hDistance⟩ :=
    fullRank_exact_physical_achievability U V ρ hd hρ σ hσ hσfull hfixed δ hδ
  have hInformation := actual_mutualInformation_le_of_exact_emission
    (jointOutput U V ρ ν hd hρ m) σ (catalystState U V ρ ν hd hρ m)
    hJoint hReturn hEmit δ hDistance.le hδ1
  exact ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean,
    hcat, hComplete, hCP, hTP, hCov, hActualMap, hActualOutput,
    hJoint, hReturn, hEmit, hSep, hDistance.trans_le hδε,
    hInformation.1, hInformation.2.trans_lt hδη⟩

end C126ActualFullRankInformationSufficiency
