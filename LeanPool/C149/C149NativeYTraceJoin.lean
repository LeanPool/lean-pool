/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ThresholdGapContinuity
public import LeanPool.C149.C149DRE41NativeYIntegral

/-! One exact static bridge from the accepted physical same-generator identity
  to the native two-label inverse-dual cutoff mass. The moving dominated
  integral and noisy-output entropy conclusion are separate. -/

@[expose] public section


noncomputable section
open Matrix Unitary MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace C149.DRE44.NativeYTraceJoin
open C003B.BlockGap C003B.QuantumEntropy
open C149.DRE41.RateLayerIntegral C149.DRE41.OutputLog
open C149.DRE41.TwoLabelFixedModel C149.DRE41.NativeSupport
open C149.DRE41.NativeYIntegral C149.DRE41.SortedOutputLog
open C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
variable {n : ℕ}

/-- A strict real spectral cutoff depends on the Hermitian operator, not on
  the selected unitary eigenframe or an ordering of tied eigenvalues. -/
theorem strict_cutoff_spectralState {K : Type*} [Fintype K] [DecidableEq K]
    (E : Matrix.unitaryGroup K ℂ) (rho : K → ℝ) (t : ℝ) :
    cfc (fun x : ℝ => if t < x then 1 else 0) (spectralState E rho) =
      (E : Matrix K K ℂ) * strictRateProjection rho t * (E : Matrix K K ℂ)ᴴ := by
  have hdiag : realDiagonal ((fun x : ℝ => if t < x then 1 else 0) ∘ rho) =
      strictRateProjection rho t := by
    ext i j
    simp only [realDiagonal, strictRateProjection, Matrix.diagonal_apply,
      Function.comp_apply]
    split_ifs <;> norm_num
  rw [spectralState, cfc_unitary_conjugate _ E (realDiagonal_isHermitian rho),
    cfc_realDiagonal]
  simp only [conjStarAlgAut_apply]
  rw [hdiag]
  rfl

omit [Nonempty H] in
/-- The sorted and unsorted strict flags agree when their underlying
  generator matrices are exactly the same, including repeated rates. -/
theorem sorted_flag_eq_native_flag
    (e : (H ⊕ H) ≃ Fin (n + 1))
    (rho : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (G₀ G₁ : Matrix H H ℂ)
    (F₀ F₁ : Matrix.unitaryGroup H ℂ)
    (gamma₀ gamma₁ : H → ℝ)
    (hsame : Matrix.reindex e e (blockState G₀ G₁) = spectralState E rho)
    (hG₀ : G₀ = spectralState F₀ gamma₀)
    (hG₁ : G₁ = spectralState F₁ gamma₁)
    (t : ℝ) :
    (E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) *
        strictRateProjection rho t * (E : Matrix _ _ ℂ)ᴴ =
      Matrix.reindex e e
        ((blockUnitary F₀ F₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ) *
          strictRateProjection (Sum.elim gamma₀ gamma₁) t *
          (blockUnitary F₀ F₁ : Matrix _ _ ℂ)ᴴ) := by
  let f : ℝ → ℝ := fun x => if t < x then 1 else 0
  have hblock : blockState G₀ G₁ =
      spectralState (blockUnitary F₀ F₁) (Sum.elim gamma₀ gamma₁) := by
    rw [hG₀,hG₁]
    exact block_spectral F₀ F₁ gamma₀ gamma₁
  have hHerm : (blockState G₀ G₁).IsHermitian := by
    rw [hblock]
    exact isHermitian_mul_mul_conjTranspose _ (realDiagonal_isHermitian _)
  calc
    _ = cfc f (spectralState E rho) :=
      (strict_cutoff_spectralState E rho t).symm
    _ = cfc f (Matrix.reindex e e (blockState G₀ G₁)) := by rw [hsame]
    _ = Matrix.reindex e e (cfc f (blockState G₀ G₁)) :=
      C149.DRE26SpectralTransport.cfc_reindex e f hHerm
    _ = Matrix.reindex e e
        ((blockUnitary F₀ F₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ) *
          strictRateProjection (Sum.elim gamma₀ gamma₁) t *
          (blockUnitary F₀ F₁ : Matrix _ _ ℂ)ᴴ) := by
      rw [hblock, strict_cutoff_spectralState]

omit [Nonempty H] in
/-- The same physical generator identity identifies the sorted inverse-dual
strict-cutoff comparison trace with the native two-label comparison mass.
The comparison remains fully complex, including within-label coherences. -/
theorem sorted_threshold_trace_eq_native_comparisonMass
    (e : (H ⊕ H) ≃ Fin (n + 1))
    (rho : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (G₀ G₁ : Matrix H H ℂ)
    (F₀ F₁ : Matrix.unitaryGroup H ℂ)
    (gamma₀ gamma₁ : H → ℝ)
    (hsame : Matrix.reindex e e (blockState G₀ G₁) = spectralState E rho)
    (hG₀ : G₀ = spectralState F₀ gamma₀)
    (hG₁ : G₁ = spectralState F₁ gamma₁)
    (C₀ C₁ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (t : ℝ) :
    let V := C149.PhysicalHS.cqVectors (k:=H) c
    let R := V * C149.PhysicalHS.reference C₀ C₁ * Vᴴ
    rTr (Matrix.reindex e e R * C149.SpectralGapConcrete.gramSupportProjection
      (((Matrix.reindex e e V)ᴴ)⁻¹ *
        ((E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) *
          strictRateProjection rho t * (E : Matrix _ _ ℂ)ᴴ))) =
      comparisonMass C₀ C₁ c
        (cutFrame F₀ (rateCut gamma₀ t))
        (cutFrame F₁ (rateCut gamma₁ t)) := by
  dsimp only
  let V := C149.PhysicalHS.cqVectors (k:=H) c
  let R := V * C149.PhysicalHS.reference C₀ C₁ * Vᴴ
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hflag := sorted_flag_eq_native_flag e rho E G₀ G₁ F₀ F₁
    gamma₀ gamma₁ hsame hG₀ hG₁ t
  have hstar : (Matrix.reindex e e V)ᴴ = Matrix.reindex e e Vᴴ := by
    change star (ψ V) = ψ (star V)
    exact (map_star ψ V).symm
  have hinv : ((Matrix.reindex e e V)ᴴ)⁻¹ =
      Matrix.reindex e e ((Vᴴ)⁻¹) := by
    rw [hstar]
    exact Matrix.inv_reindex e e (Vᴴ)
  have hD : ((Matrix.reindex e e V)ᴴ)⁻¹ *
      ((E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) *
        strictRateProjection rho t * (E : Matrix _ _ ℂ)ᴴ) =
      Matrix.reindex e e ((Vᴴ)⁻¹ *
        ((blockUnitary F₀ F₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ) *
          strictRateProjection (Sum.elim gamma₀ gamma₁) t *
          (blockUnitary F₀ F₁ : Matrix _ _ ℂ)ᴴ)) := by
    rw [hinv, hflag]
    exact (map_mul ψ _ _).symm
  rw [hD, C149.DRE26SpectralTransport.gramSupportProjection_reindex]
  change rTr (ψ R * ψ _) = _
  rw [← map_mul]
  change rTr (Matrix.reindex e e _) = _
  exact (C149.DRE26SpectralTransport.rTr_reindex e _).trans
    (block_cutoff_physical_mass C₀ C₁ c hc hc1 F₀ F₁ gamma₀ gamma₁ t)

omit [Nonempty H] in
/-- The sorted fixed inverse-dual cutoff mass, integrated over the full
source rate window, is exactly the native two-label Y functional. This is a
static limit identity; passage of the moving physical mass through the
integral and output-log profile is separate. -/
theorem sorted_threshold_integral_eq_native_Y
    (e : (H ⊕ H) ≃ Fin (n + 1))
    (rho : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (G₀ G₁ : Matrix H H ℂ)
    (F₀ F₁ : Matrix.unitaryGroup H ℂ)
    (gamma₀ gamma₁ : H → ℝ)
    (hsame : Matrix.reindex e e (blockState G₀ G₁) = spectralState E rho)
    (hG₀ : G₀ = spectralState F₀ gamma₀)
    (hG₁ : G₁ = spectralState F₁ gamma₁)
    (C₀ C₁ : Matrix H H ℂ) (c beta : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hlo₀ : ∀ i, 0 ≤ gamma₀ i) (hlo₁ : ∀ i, 0 ≤ gamma₁ i)
    (hhi₀ : ∀ i, gamma₀ i ≤ beta) (hhi₁ : ∀ i, gamma₁ i ≤ beta) :
    let V := C149.PhysicalHS.cqVectors (k:=H) c
    let R := V * C149.PhysicalHS.reference C₀ C₁ * Vᴴ
    (∫ t in 0..beta,
      rTr (Matrix.reindex e e R * C149.SpectralGapConcrete.gramSupportProjection
        (((Matrix.reindex e e V)ᴴ)⁻¹ *
          ((E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) *
            strictRateProjection rho t * (E : Matrix _ _ ℂ)ᴴ)))) =
      physicalRateOutput C₀ C₁ c beta F₀ F₁ gamma₀ gamma₁ := by
  dsimp only
  calc
    _ = ∫ t in 0..beta, comparisonMass C₀ C₁ c
          (cutFrame F₀ (rateCut gamma₀ t))
          (cutFrame F₁ (rateCut gamma₁ t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact sorted_threshold_trace_eq_native_comparisonMass e rho E G₀ G₁
        F₀ F₁ gamma₀ gamma₁ hsame hG₀ hG₁ C₀ C₁ c hc hc1 t
    _ = physicalRateOutput C₀ C₁ c beta F₀ F₁ gamma₀ gamma₁ := by
      exact (fixedLayer_twoLabel_comparisonMassIntegral e C₀ C₁ c beta
        hc hc1 F₀ F₁ gamma₀ gamma₁ hlo₀ hlo₁ hhi₀ hhi₁).symm.trans
        (fixedLayer_twoLabel_physicalRateOutput e C₀ C₁ c beta
          hc hc1 F₀ F₁ gamma₀ gamma₁ hlo₀ hlo₁ hhi₀ hhi₁)

end C149.DRE44.NativeYTraceJoin
