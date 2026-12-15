/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingTraceIntegral

/-! C149/C003-B DRE44: the physical moving trace limit is the native
two-label Y functional of the extracted capped generators. Spectral frames
and caps are derived from the extracted physical PSD/order bounds. -/

@[expose] public section


noncomputable section
open Matrix Filter MeasureTheory Unitary
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingTraceNativeY
open C003B.BlockGap C003B.QuantumEntropy
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE41.SortedOutputLog C149.DRE41.OutputLog
open C149.DRE41.NativeYIntegral C149.DRE41.NativeSupport
open C149.DRE41.TwoLabelFixedModel
open C149.DRE41.RateLayerIntegral C149.DRE43ThresholdSupport
open C149.DRE44.PhysicalCrossedExtraction
open C149.DRE44.MovingTraceIntegral
open C149.DRE44.NativeYTraceJoin

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- A physical positive semidefinite generator with a Loewner cap has an
ordinary full spectral frame whose every eigenrate obeys the same cap. -/
theorem bounded_generator_spectral (G : Matrix H H ℂ) (b : ℝ)
    (hG0 : 0 ≤ G) (hGb : G ≤ b • (1 : Matrix H H ℂ)) :
    let hG : G.PosSemidef := hG0.posSemidef
    let F := hG.isHermitian.eigenvectorUnitary
    let gamma := hG.isHermitian.eigenvalues
    G = spectralState F gamma ∧
      (∀ i, 0 ≤ gamma i) ∧ (∀ i, gamma i ≤ b) := by
  dsimp only
  let hG : G.PosSemidef := hG0.posSemidef
  let hH := hG.isHermitian
  let F := hH.eigenvectorUnitary
  let gamma := hH.eigenvalues
  have hres : (b • (1 : Matrix H H ℂ) - G).PosSemidef := by
    exact (sub_nonneg.mpr hGb).posSemidef
  have hspec : G = spectralState F gamma := by
    simpa [spectralState, realDiagonal, Function.comp_def,
      star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, F, gamma] using
      hH.spectral_theorem
  refine ⟨hspec, hG.eigenvalues_nonneg, ?_⟩
  intro i
  have hdiag : (F : Matrix H H ℂ)ᴴ * G * F = realDiagonal gamma := by
    simpa only [conjStarAlgAut_star_apply, realDiagonal, Function.comp_def,
      star_eq_conjTranspose, F, gamma, RCLike.ofReal_eq_complex_ofReal] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hp := hres.conjTranspose_mul_mul_same (F : Matrix H H ℂ)
  have heq : (F : Matrix H H ℂ)ᴴ *
      (b • (1 : Matrix H H ℂ) - G) * F =
      b • (1 : Matrix H H ℂ) - realDiagonal gamma := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      show (F : Matrix H H ℂ)ᴴ * F = 1 from coe_star_mul_self F, hdiag]
  rw [heq] at hp
  have hi := hp.diag_nonneg (i := i)
  simpa [realDiagonal] using hi

/-- On one actual physical crossed-floor subsequence, the moving comparison
trace against the normalized finite-T model logarithm tends to the native
two-label Y of the extracted generators and limiting physical comparison.
The spectral bases/rates are selected from those generators, not postulated. -/
theorem physical_crossed_moving_trace_native_Y
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    let raw k := crossedRawRates
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let rho k := crossedSortedRates
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let E k := crossedSortedFrame
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := fullCoordinateEquiv (H := H)
    let e k := sortedIndexEquiv e₀ (raw k)
    let V := frame (H := H) (canonicalQubitFrame c)
    let W k := Matrix.reindex (e k) (e k) V
    let R k := Matrix.reindex (e k) (e k)
      (V * blockState (C₀ k) (τ-C₀ k) * Vᴴ)
    ∃ (φ : ℕ → ℕ)
      (eInf : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1))
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)
      (C₀lim G₀ G₁ : Matrix H H ℂ)
      (F₀ F₁ : Matrix.unitaryGroup H ℂ)
      (gamma₀ gamma₁ : H → ℝ),
      StrictMono φ ∧ Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix H H ℂ) ∧
      G₀ * τ * G₁ = 0 ∧
      Matrix.reindex eInf eInf (blockState G₀ G₁) =
        spectralState EInf rhoInf ∧
      G₀ = spectralState F₀ gamma₀ ∧
      G₁ = spectralState F₁ gamma₁ ∧
      (∀ i, 0 ≤ gamma₀ i ∧ gamma₀ i ≤ β) ∧
      (∀ i, 0 ≤ gamma₁ i ∧ gamma₁ i ≤ α) ∧
      Tendsto (fun k => rTr
        (R (φ k) * ((-((time (φ k))⁻¹)) •
          CFC.log (exponentialModel (rho (φ k)) (E (φ k))
            (W (φ k)) (time (φ k)))))) atTop
        (𝓝 (physicalRateOutput C₀lim (τ-C₀lim) c β
          F₀ F₁ gamma₀ gamma₁)) := by
  dsimp only
  let raw k := crossedRawRates
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let rho k := crossedSortedRates
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let E k := crossedSortedFrame
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let e₀ := fullCoordinateEquiv (H := H)
  let e k := sortedIndexEquiv e₀ (raw k)
  let V := frame (H := H) (canonicalQubitFrame c)
  let W k := Matrix.reindex (e k) (e k) V
  let R k := Matrix.reindex (e k) (e k)
    (V * blockState (C₀ k) (τ-C₀ k) * Vᴴ)
  obtain ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    hφ, hC, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap,
    hcompat, hsame, htrace⟩ :=
    physical_crossed_moving_trace_integral A₀ A₁ C₀ τ
      hA₀ hA₁ hsum hC₀ hτ1 time htime htime1 α β hα hαβ c hc hc1
  let hpsd₀ : G₀.PosSemidef := hG₀nonneg.posSemidef
  let hpsd₁ : G₁.PosSemidef := hG₁nonneg.posSemidef
  let F₀ := hpsd₀.isHermitian.eigenvectorUnitary
  let F₁ := hpsd₁.isHermitian.eigenvectorUnitary
  let gamma₀ := hpsd₀.isHermitian.eigenvalues
  let gamma₁ := hpsd₁.isHermitian.eigenvalues
  obtain ⟨hspec₀, hγ₀lo, hγ₀hi⟩ :=
    bounded_generator_spectral G₀ β hG₀nonneg hG₀cap
  obtain ⟨hspec₁, hγ₁lo, hγ₁hi⟩ :=
    bounded_generator_spectral G₁ α hG₁nonneg hG₁cap
  have hY := sorted_threshold_integral_eq_native_Y eInf rhoInf EInf
    G₀ G₁ F₀ F₁ gamma₀ gamma₁ hsame hspec₀ hspec₁
    C₀lim (τ-C₀lim) c β hc.le hc1
    hγ₀lo hγ₁lo hγ₀hi (fun i => (hγ₁hi i).trans hαβ)
  have hY' :
      (∫ t in 0..β, rTr
          (Matrix.reindex eInf eInf
            (V * blockState C₀lim (τ-C₀lim) * Vᴴ) *
          C149.SpectralGapConcrete.gramSupportProjection
            ((((Matrix.reindex eInf eInf V)ᴴ)⁻¹) *
              ((EInf : Matrix _ _ ℂ) * strictRateProjection rhoInf t *
                (EInf : Matrix _ _ ℂ)ᴴ)))) =
        physicalRateOutput C₀lim (τ-C₀lim) c β F₀ F₁ gamma₀ gamma₁ := by
    simpa only [V, canonical_frame_eq, blockState,
      C149.PhysicalHS.reference] using hY
  refine ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    F₀, F₁, gamma₀, gamma₁, hφ, hC, hG₀nonneg, hG₀cap,
    hG₁nonneg, hG₁cap, hcompat, hsame, hspec₀, hspec₁,
    (fun i => ⟨hγ₀lo i, hγ₀hi i⟩),
    (fun i => ⟨hγ₁lo i, hγ₁hi i⟩), ?_⟩
  rw [← hY']
  exact htrace

end C149.DRE44.MovingTraceNativeY
