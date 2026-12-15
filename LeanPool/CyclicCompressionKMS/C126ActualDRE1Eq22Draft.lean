/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumConditionalAFWDraft
public import LeanPool.CyclicCompressionKMS.C126ActualG0FiniteIndexCyclicBindingDraft

/-!
Actual finite-dimensional Eq.(22) and the literal cyclic and finite-index
information limits. The first factor is the emitted target. The second is
the whole returned catalyst, including every flag and coset sector. All
entropies, densities, marginals and half trace distances are actual accepted
matrix definitions. Only the emitted target cardinal enters the modulus;
the catalyst dimension may vary with the implementation index.
-/

@[expose] public section

noncomputable section
namespace C126ActualDRE1Eq22Draft

open Matrix Filter C126TypedCyclicDraft C126QuantumEntropy
open C126TraceNormCore
open C126QuantumConditionalAFW C126TypedCyclicPhysicalRealization
open C126ContinuousLawPhysicalStates C126ContinuousCyclicCorrelation
open scoped Matrix Kronecker ComplexOrder MatrixOrder Topology
attribute [local instance] Classical.propDecidable

section ActualDensity
variable {A B : Type} [Fintype A] [Fintype B]

/-- Actual emitted marginal density, derived from the actual joint density. -/
theorem emitted_density (X : Matrix (A × B) (A × B) ℂ) (hX : Density X) :
    Density (Matrix.of (rightTrace X)) :=
  ⟨SubadditivityDraft.rightTrace_posSemidef X hX.1,
    (SubadditivityDraft.trace_rightTrace X).trans hX.2⟩

/-- Eq.(22) at the actual distance to the actual emitted marginal tensor the
whole returned catalyst. Return derives tau's density; no continuity, Jordan
or desired information bound is an incoming premise. -/
theorem actualDRE1Eq22
    (X : Matrix (A × B) (A × B) ℂ) (tau : Matrix B B ℂ)
    (hX : Density X) (hReturn : Matrix.of (leftTrace X) = tau) :
    0 ≤ mutualInformation X ∧
    mutualInformation X ≤ conditionalModulus (Fintype.card A)
      (traceNorm (X - Matrix.of (rightTrace X) ⊗ₖ tau) / 2) := by
  have hA := emitted_density X hX
  have hB : Density tau := hReturn ▸ FlaggedBlockDraft.leftTrace_density X hX
  have hP : Density (Matrix.of (rightTrace X) ⊗ₖ tau) :=
    tensor_density (rightTrace X) tau hA hB
  have hI := mutualInformation_eq_product_conditional_sub X
    (Matrix.of (rightTrace X)) tau hA.1 hB.1 hA.2 hB.2 rfl hReturn
  refine ⟨SubadditivityDraft.mutualInformation_nonneg_density X hX.1 hX.2, ?_⟩
  have habs : mutualInformation X ≤
      |conditionalEntropy X - conditionalEntropy (Matrix.of (rightTrace X) ⊗ₖ tau)| := by
    rw [hI, abs_sub_comm]
    exact le_abs_self _
  exact habs.trans (conditionalEntropy_traceNorm X
    (Matrix.of (rightTrace X) ⊗ₖ tau) hX.1 hP.1 hX.2 hP.2)

/-- Literal source tolerance delta is bounded above by one. Its nonnegativity
is derived from the actual half-distance. The coefficient is exactly one h2. -/
theorem actualDRE1Eq22_le_tolerance
    (X : Matrix (A × B) (A × B) ℂ) (tau : Matrix B B ℂ)
    (hX : Density X) (hReturn : Matrix.of (leftTrace X) = tau)
    (δ : ℝ) (hδ : traceNorm (X - Matrix.of (rightTrace X) ⊗ₖ tau) / 2 ≤ δ)
    (hδ1 : δ ≤ 1) :
    0 ≤ mutualInformation X ∧
    mutualInformation X ≤ 2*δ*Real.log (Fintype.card A) +
      (1+δ)*Real.binEntropy (δ/(1+δ)) := by
  have h := actualDRE1Eq22 X tau hX hReturn
  exact ⟨h.1, h.2.trans (conditionalModulus_mono (Fintype.card A)
    (log_target_card_nonneg X hX.2)
    (div_nonneg (traceNorm_nonneg _) (by norm_num)) hδ hδ1)⟩

end ActualDensity

section LiteralCyclic
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualFullStabilizerCyclicFamilyDraft

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (σ : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

omit [T2Space G] in
/-- Every literal cyclic output has the target-only actual-distance bound.
The catalyst includes the entire cyclic flag and all tensor sectors. -/
theorem cyclic_mutualInformation_bounds (hσ : Density (Matrix.of σ)) (m : ℕ) :
    0 ≤ mutualInformation (Matrix.of (jointOutput U V ρ σ hd hρ m)) ∧
    mutualInformation (Matrix.of (jointOutput U V ρ σ hd hρ m)) ≤
      conditionalModulus (Fintype.card T) (correlationError U V ρ σ hd hρ m) := by
  have hX := (actual_physical_bounds U V ρ σ hd hρ hσ m).2.2.1
  have hReturn := congrArg Matrix.of (whole_catalyst_return U V ρ σ hd hρ hσ m)
  exact actualDRE1Eq22 (Matrix.of (jointOutput U V ρ σ hd hρ m))
    (Matrix.of (catalystState U V ρ σ hd hρ m)) hX hReturn

omit [T2Space G] in
/-- The actual constructed error convergence, under full stabilizer inclusion,
forces mutual information to zero while the whole catalyst type varies. -/
theorem cyclic_mutualInformation_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : FullStabilizerInclusion U V ρ σ) :
    Tendsto (fun m : ℕ => mutualInformation (Matrix.of (jointOutput U V ρ σ hd hρ m)))
      atTop (𝓝 0) := by
  have hUpper := (conditionalModulus_tendsto_zero (Fintype.card T)).comp
    (correlationError_tendsto_zero U V ρ σ hd hρ hσ hH)
  exact squeeze_zero
    (fun m => (cyclic_mutualInformation_bounds U V ρ σ hd hρ hσ m).1)
    (fun m => (cyclic_mutualInformation_bounds U V ρ σ hd hρ hσ m).2) hUpper

end LiteralCyclic

section LiteralFiniteIndex
open C126HaarOrbitDataDraft C126ActualG0FiniteIndexCyclicBindingDraft

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [LocallyConnectedSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ}

local notation "K₀" => Subgroup.connectedComponentOfOne G

/-- The finite coset index of the identity component used in the ambient form of Equation (22). -/
local instance identityCosetFintype : Fintype (G ⧸ K₀) :=
  C126ActualG0FiniteIndexCyclicBindingDraft.identityCosetFintype

variable (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (σ : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

omit [T2Space G] in
/-- The literal ambient output is compared with its actual emitted marginal
and the ENTIRE enlarged returned catalyst, with no coset dimension factor. -/
theorem ambient_mutualInformation_bounds (hσ : Density (Matrix.of σ)) (m : ℕ) :
    0 ≤ mutualInformation (ambientOutput US hUS UT hUT ρ σ hd hρ m) ∧
    mutualInformation (ambientOutput US hUS UT hUT ρ σ hd hρ m) ≤
      conditionalModulus (Fintype.card T)
        (ambientCorrelationError US hUS UT hUT ρ σ hd hρ m) := by
  have hX := ambientOutput_density US hUS UT hUT ρ σ hd hρ hσ m
  have hReturn : Matrix.of (leftTrace (ambientOutput US hUS UT hUT ρ σ hd hρ m)) =
      ambientTau US hUS UT hUT ρ σ hd hρ m :=
    ambient_whole_return US hUS UT hUT ρ σ hd hρ hσ m
  exact actualDRE1Eq22 (ambientOutput US hUS UT hUT ρ σ hd hρ m)
    (ambientTau US hUS UT hUT ρ σ hd hρ m) hX hReturn

omit [T2Space G] in
/-- The source identity-component intersection criterion is retained exactly.
Convergence is derived from the accepted actual ambient error theorem. -/
theorem ambient_mutualInformation_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : ∀ g : G, g ∈ K₀ →
      conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
      conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ) :
    Tendsto (fun m : ℕ => mutualInformation (ambientOutput US hUS UT hUT ρ σ hd hρ m))
      atTop (𝓝 0) := by
  have hError := (ambient_errors_tendsto_zero US hUS UT hUT ρ σ hd hρ hσ hH).2.1
  have hUpper := (conditionalModulus_tendsto_zero (Fintype.card T)).comp hError
  exact squeeze_zero
    (fun m => (ambient_mutualInformation_bounds US hUS UT hUT ρ σ hd hρ hσ m).1)
    (fun m => (ambient_mutualInformation_bounds US hUS UT hUT ρ σ hd hρ hσ m).2) hUpper

end LiteralFiniteIndex


end C126ActualDRE1Eq22Draft
