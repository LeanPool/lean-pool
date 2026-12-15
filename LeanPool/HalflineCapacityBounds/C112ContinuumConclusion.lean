/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalCompression
public import LeanPool.HalflineCapacityBounds.C112HilbertSpectralFilling
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! The continuum conclusions of Theorem 1, specialized using the actual
full-line and half-line operators and their physical compression. -/

@[expose] public section


noncomputable section

namespace C112

open InnerProductSpace ContinuousLinearMap Hilbert
open scoped ComplexOrder ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}


private theorem continuumBackflowConclusion_of_trace_and_trials
    (b : HilbertBasis ι ℂ H) {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (htrace : positiveParticleTrace b D⁺ ≠ ∞)
    (htrials : ∀ n : ℕ, ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] H,
      ∀ x, x ≠ 0 → 0 < (inner ℂ (D (f x)) (f x)).re) :
    ContinuumBackflowConclusion b D := by
  have hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  have hinfinite := positiveModeIndices_infinite_of_trials b hD htrace htrials
  have horth := orthonormal_densityEigenvector D⁺ hp
  have heig (i : DensityEigenIndex D⁺) (hi : 0 < densityOccupation D⁺ i) :
      D (densityEigenvector D⁺ i) = (densityOccupation D⁺ i : ℂ) • densityEigenvector D⁺ i := by
    apply apply_eq_smul_of_posPart_apply_eq_smul D hD
    · exact_mod_cast hi.ne'
    · rw [densityOccupation_coe D⁺ hp i]
      exact densityEigenvector_eigen D⁺ i
  refine {
    positiveTrace_ne_top := htrace
    positivePart_traceClass := ?_
    infinitelyMany_positiveModes := hinfinite
    positiveModes_eigen := ⟨horth, heig⟩
    fixedParticle_filling := ?_
    fixedParticle_capacity := fixedParticle_capacity_isLUB b hD htrace
    finiteMean_capacity := finiteMean_capacity_isLUB b hD htrace
    finiteMean_strict := fun _ hG hC hGfinite =>
      finiteMean_signedObservableTrace_lt_capacity b hD hG hC hGfinite htrace hinfinite
  }
  · have heq : (fun i => ‖rankOne ℂ (CFC.sqrt D⁺ (b i)) (CFC.sqrt D⁺ (b i))‖) =
        particleDiagonal b D⁺ := funext (norm_rankOne_sqrt_eq_particleDiagonal b hp)
    exact ⟨heq.symm ▸ summable_particleDiagonal_of_trace_ne_top b hp htrace,
      hasSum_rankOne_sqrt_of_trace_ne_top b hp htrace⟩
  · intro N
    obtain ⟨s, hcard, hs, hlead, hmax⟩ := fixedParticle_exact_filling b hD htrace hinfinite N
    refine ⟨s, hcard, hs, hlead, hmax, filledDensity_positive _ s, filledDensity_pauli horth s,
      ?_, signedObservableTrace_filledDensity b D horth s _ (fun i hi => heig i (hs i hi))⟩
    rw [positiveParticleTrace_filledDensity b horth s, hcard]

/-- Physical Theorem 1 from the corrected finite positive trace and the
ordinary positive trial spaces. The checked physical compression transfers
the trace bound to the half-line and the positive trials to the full line. -/
theorem continuumTheoremOne {κ : Type*}
    (c : HilbertBasis κ ℂ FullLine) (b : HilbertBasis ι ℂ PositiveMomentumL2)
    (hcorrected : positiveParticleTrace c (positiveOperatorPart correctedBackflow) ≠ ∞)
    (hordinaryTrials : ∀ n : ℕ, ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] PositiveMomentumL2,
      ∀ x, x ≠ 0 → 0 < (inner ℂ (ordinaryBackflow (f x)) (f x)).re) :
    positiveParticleTrace b (positiveOperatorPart ordinaryBackflow) ≤
      positiveParticleTrace c (positiveOperatorPart correctedBackflow) ∧
      ContinuumBackflowConclusion c correctedBackflow ∧
      ContinuumBackflowConclusion b ordinaryBackflow := by
  have hcompress :
      positiveParticleTrace b (positiveOperatorPart ordinaryBackflow) ≤
        positiveParticleTrace c (positiveOperatorPart correctedBackflow) := by
    rw [ordinaryBackflow_eq_corrected_compression]
    have hi : ‖positiveMomentumInclusion‖ ≤ 1 := by
      unfold positiveMomentumInclusion
      exact (extendRegion _ measurableSet_Ioi).norm_toContinuousLinearMap_le
    exact positiveParticleTrace_positivePart_compress_le b c positiveMomentumInclusion hi
      correctedBackflow_selfAdjoint
  have hcorrectedTrials (n : ℕ) :
      ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] FullLine,
        ∀ x, x ≠ 0 → 0 < (inner ℂ (correctedBackflow (f x)) (f x)).re := by
    obtain ⟨f, hf⟩ := hordinaryTrials n
    refine ⟨positiveMomentumInclusion.comp f, fun x hx => ?_⟩
    have h := hf x hx
    rw [ordinaryBackflow_eq_corrected_compression] at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using h
  exact ⟨hcompress,
    continuumBackflowConclusion_of_trace_and_trials c correctedBackflow_selfAdjoint
      hcorrected hcorrectedTrials,
    continuumBackflowConclusion_of_trace_and_trials b ordinaryBackflow_selfAdjoint
      (ne_top_of_le_ne_top hcorrected hcompress) hordinaryTrials⟩


end C112
end
