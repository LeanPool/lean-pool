/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41SortedOutputLog
public import LeanPool.C149.C149DRE41NativeSupport
public import LeanPool.C149.C149.DRE26SpectralTransport
public import LeanPool.C149.C149.DRE43RateSupport

/-! Finite scalar native-Y identification for the fixed sorted inverse-dual
layer operator. Full rate bounds are explicit. No physical entropy limit,
variable exact-input scale or optimizer is asserted. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Unitary
open scoped MatrixOrder ComplexOrder

namespace C149.DRE41.NativeYIntegral
open C003B.BlockGap C149.DRE43ThresholdSupport
open C149.DRE41.SortedOutputLog C149.DRE41.RateLayerIntegral
open C149.DRE41.NativeSupport C149.DRE41.TwoLabelFixedModel

variable {K L H J₀ J₁ : Type*}
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
  [Fintype H] [DecidableEq H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]
  {n : ℕ}

omit [Fintype K] [Fintype L] in
/-- Reindex rates together with spectral columns; strict thresholds, ties and
empty selections are preserved at every threshold. -/
theorem strictRateProjection_reindex (e : K ≃ L) (rho : K → ℝ) (t : ℝ) :
    strictRateProjection (rho ∘ e.symm) t =
      Matrix.reindex e e (strictRateProjection rho t) := by
  ext i j
  simp [strictRateProjection, Matrix.reindex_apply, Matrix.diagonal_apply,
    e.symm.injective.eq_iff]

/-- The whole inverse-dual support trace is unchanged under a single fixed
index equivalence, without a diagonal-comparison assumption. -/
theorem cutoff_trace_reindex (e : K ≃ L) (rho : K → ℝ)
    (E : Matrix.unitaryGroup K ℂ) (V R : Matrix K K ℂ) (t : ℝ) :
    rTr (Matrix.reindex e e R * C149.SpectralGapConcrete.gramSupportProjection
      (((Matrix.reindex e e V)ᴴ)⁻¹ *
        ((reindexUnitary e E : Matrix L L ℂ) *
          strictRateProjection (rho ∘ e.symm) t *
          (reindexUnitary e E : Matrix L L ℂ)ᴴ))) =
    rTr (R * C149.SpectralGapConcrete.gramSupportProjection
      ((Vᴴ)⁻¹ * ((E : Matrix K K ℂ) * strictRateProjection rho t *
        (E : Matrix K K ℂ)ᴴ))) := by
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hstar : (Matrix.reindex e e V)ᴴ = Matrix.reindex e e Vᴴ := by
    change star (ψ V) = ψ (star V)
    exact (map_star ψ V).symm
  have hinv : ((Matrix.reindex e e V)ᴴ)⁻¹ = Matrix.reindex e e ((Vᴴ)⁻¹) := by
    rw [hstar]
    exact Matrix.inv_reindex e e (Vᴴ)
  have hcut :
      (reindexUnitary e E : Matrix L L ℂ) *
        strictRateProjection (rho ∘ e.symm) t *
        (reindexUnitary e E : Matrix L L ℂ)ᴴ =
      Matrix.reindex e e ((E : Matrix K K ℂ) * strictRateProjection rho t *
        (E : Matrix K K ℂ)ᴴ) := by
    rw [strictRateProjection_reindex]
    change ψ (E : Matrix K K ℂ) * ψ (strictRateProjection rho t) *
      star (ψ (E : Matrix K K ℂ)) =
      ψ ((E : Matrix K K ℂ) * strictRateProjection rho t * star (E : Matrix K K ℂ))
    rw [map_mul, map_mul, map_star]
  have hD : ((Matrix.reindex e e V)ᴴ)⁻¹ *
      ((reindexUnitary e E : Matrix L L ℂ) *
        strictRateProjection (rho ∘ e.symm) t *
        (reindexUnitary e E : Matrix L L ℂ)ᴴ) =
      Matrix.reindex e e ((Vᴴ)⁻¹ *
        ((E : Matrix K K ℂ) * strictRateProjection rho t * (E : Matrix K K ℂ)ᴴ)) := by
    rw [hinv, hcut]
    exact (map_mul ψ _ _).symm
  rw [hD, C149.DRE26SpectralTransport.gramSupportProjection_reindex]
  change rTr (ψ R * ψ _) = _
  rw [← map_mul]
  exact C149.DRE26SpectralTransport.rTr_reindex e _

/-- Undo the accepted fixed sorting once, obtaining the literal strict-cutoff
integral for arbitrary finite spectral indices and arbitrary complex comparison.
Both rate bounds are explicit, including zero/tied rates and beta=0. -/
theorem fixedLayer_trace_integral (e₀ : K ≃ Fin (n + 1))
    (rho : K → ℝ) (beta : ℝ)
    (hlo : ∀ i, 0 ≤ rho i) (hhi : ∀ i, rho i ≤ beta)
    (E : Matrix.unitaryGroup K ℂ) (V R : Matrix K K ℂ) (hV : IsUnit V) :
    rTr (R * fixedLayerOperator e₀ rho E V) =
      ∫ t in 0..beta,
        rTr (R * C149.SpectralGapConcrete.gramSupportProjection
          ((Vᴴ)⁻¹ * ((E : Matrix K K ℂ) *
            strictRateProjection rho t * (E : Matrix K K ℂ)ᴴ))) := by
  let e := sortedIndexEquiv e₀ rho
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hV' : IsUnit (Matrix.reindex e e V) :=
    hV.map (Matrix.reindexAlgEquiv ℂ ℂ e)
  have hback : Matrix.reindex e e (fixedLayerOperator e₀ rho E V) =
      C149.DRE41.OutputLog.rateLayerOperator (sortedRates e₀ rho)
        (reindexUnitary e E) (Matrix.reindex e e V) := by
    ext i j
    simp [fixedLayerOperator, e, Matrix.reindex_apply]
  have htrace : rTr (R * fixedLayerOperator e₀ rho E V) =
      rTr (Matrix.reindex e e R *
        C149.DRE41.OutputLog.rateLayerOperator (sortedRates e₀ rho)
          (reindexUnitary e E) (Matrix.reindex e e V)) := by
    calc
      rTr (R * fixedLayerOperator e₀ rho E V) =
          rTr (Matrix.reindex e e (R * fixedLayerOperator e₀ rho E V)) :=
        (C149.DRE26SpectralTransport.rTr_reindex e _).symm
      _ = _ := by
        change rTr (ψ (R * fixedLayerOperator e₀ rho E V)) = _
        rw [map_mul]
        exact congrArg (fun A => rTr (Matrix.reindex e e R * A)) hback
  rw [htrace, rateLayer_trace_integral (sortedRates e₀ rho)
    (sortedRates_antitone e₀ rho) beta (fun i => hlo _) (fun i => hhi _)
    (reindexUnitary e E) (Matrix.reindex e e V) (Matrix.reindex e e R) hV']
  apply intervalIntegral.integral_congr
  intro t _
  exact cutoff_trace_reindex e rho E V R t

/-- Two-label native physical Y for arbitrary full complex unitary bases and
bounded nonnegative rates, with both comparison coherences retained. -/
theorem fixedLayer_twoLabel_physicalRateOutput
    (e₀ : (H ⊕ H) ≃ Fin (n + 1)) (C₀ C₁ : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (E₀ E₁ : Matrix.unitaryGroup H ℂ) (rho₀ rho₁ : H → ℝ)
    (hlo₀ : ∀ i, 0 ≤ rho₀ i) (hlo₁ : ∀ i, 0 ≤ rho₁ i)
    (hhi₀ : ∀ i, rho₀ i ≤ beta) (hhi₁ : ∀ i, rho₁ i ≤ beta) :
    rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
        (C149.PhysicalHS.cqVectors c)ᴴ) *
      fixedLayerOperator e₀ (Sum.elim rho₀ rho₁) (blockUnitary E₀ E₁)
        (C149.PhysicalHS.cqVectors c)) =
      physicalRateOutput C₀ C₁ c beta E₀ E₁ rho₀ rho₁ := by
  rw [fixedLayer_trace_integral e₀ (Sum.elim rho₀ rho₁) beta
    (by intro i; cases i <;> simp_all)
    (by intro i; cases i <;> simp_all)
    (blockUnitary E₀ E₁) _ _ (C149.PhysicalHS.cqVectors_isUnit hc hc1)]
  unfold physicalRateOutput
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [block_cutoff_support _ (C149.PhysicalHS.cqVectors_isUnit hc hc1)]

/-- The same finite scalar identity in the literal native compressed inverse-Q
comparisonMass formula (DRE41 (41.2)/(41.4)), including every empty cut. -/
theorem fixedLayer_twoLabel_comparisonMassIntegral
    (e₀ : (H ⊕ H) ≃ Fin (n + 1)) (C₀ C₁ : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (E₀ E₁ : Matrix.unitaryGroup H ℂ) (rho₀ rho₁ : H → ℝ)
    (hlo₀ : ∀ i, 0 ≤ rho₀ i) (hlo₁ : ∀ i, 0 ≤ rho₁ i)
    (hhi₀ : ∀ i, rho₀ i ≤ beta) (hhi₁ : ∀ i, rho₁ i ≤ beta) :
    rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
        (C149.PhysicalHS.cqVectors c)ᴴ) *
      fixedLayerOperator e₀ (Sum.elim rho₀ rho₁) (blockUnitary E₀ E₁)
        (C149.PhysicalHS.cqVectors c)) =
      ∫ t in 0..beta, comparisonMass C₀ C₁ c
        (cutFrame E₀ (rateCut rho₀ t)) (cutFrame E₁ (rateCut rho₁ t)) := by
  rw [fixedLayer_trace_integral e₀ (Sum.elim rho₀ rho₁) beta
    (by intro i; cases i <;> simp_all)
    (by intro i; cases i <;> simp_all)
    (blockUnitary E₀ E₁) _ _ (C149.PhysicalHS.cqVectors_isUnit hc hc1)]
  apply intervalIntegral.integral_congr
  intro t _
  exact block_cutoff_physical_mass C₀ C₁ c hc hc1 E₀ E₁ rho₀ rho₁ t

/-- The literal capped-model operator equals native physical Y under explicit
bounds on its complete ordinary spectra, including complementary zero modes.
Deriving those bounds is separate from this scalar transport theorem. -/
theorem cappedLayer_physicalRateOutput [Nonempty H]
    (C₀ C₁ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (gamma₀ : J₀ → ℝ) (gamma₁ : J₁ → ℝ) (alpha beta : ℝ)
    (hlo : ∀ i, 0 ≤ cappedFullRates U₀ U₁ gamma₀ gamma₁ alpha beta i)
    (hhi : ∀ i, cappedFullRates U₀ U₁ gamma₀ gamma₁ alpha beta i ≤ beta) :
    rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
        (C149.PhysicalHS.cqVectors c)ᴴ) *
      cappedLayerOperator c U₀ U₁ gamma₀ gamma₁ alpha beta) =
      physicalRateOutput C₀ C₁ c beta
        (cappedGeneratorHermitian U₀ gamma₀ beta).eigenvectorUnitary
        (cappedGeneratorHermitian U₁ gamma₁ alpha).eigenvectorUnitary
        (cappedGeneratorHermitian U₀ gamma₀ beta).eigenvalues
        (cappedGeneratorHermitian U₁ gamma₁ alpha).eigenvalues := by
  exact fixedLayer_twoLabel_physicalRateOutput fullCoordinateEquiv C₀ C₁ c beta hc hc1
    _ _ _ _ (fun i => hlo (.inl i)) (fun i => hlo (.inr i))
    (fun i => hhi (.inl i)) (fun i => hhi (.inr i))

end C149.DRE41.NativeYIntegral
