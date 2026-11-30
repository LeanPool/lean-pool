/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149NativeYTraceJoin

/-! C149/C003-B DRE44: moving physical crossed-floor trace transfer.
This takes the same extracted physical subsequence and moving comparison to
the strict inverse-dual trace integral. The static native-Y identification is
provided by `C149NativeYTraceJoin`; actual noisy-output entropy and the
all-input profile are separate. -/

@[expose] public section


noncomputable section
open Matrix Filter MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingTraceIntegral
open C003B.BlockGap
open C003B.QuantumEntropy
open C149.DRE41.NoisyOutputOrder
open C149.DRE41.PhysicalWitness
open C149.DRE41.SortedOutputLog
open C149.DRE41.OutputLog
open C149.DRE41.RateLayerIntegral
open C149.DRE44.PhysicalCrossedExtraction
open C149.DRE44.PhysicalSortedModelJoin
open C149.DRE44.SameFrameGeneratorJoin
open C149.DRE44.MovingModelLimit

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The real trace of the actual moving comparison against the normalized
logarithm of the physical crossed-floor spectral model tends to the finite
inverse-dual mass integral. The comparison is not frozen before the limit.
Rates can cross or tie, and the input blocks can be singular before flooring. -/
theorem physical_crossed_moving_trace_integral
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
      (C₀lim G₀ G₁ : Matrix H H ℂ),
      StrictMono φ ∧ Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix H H ℂ) ∧
      G₀ * τ * G₁ = 0 ∧
      Matrix.reindex eInf eInf (blockState G₀ G₁) =
        spectralState EInf rhoInf ∧
      Tendsto (fun k => rTr
        (R (φ k) * ((-((time (φ k))⁻¹)) •
          CFC.log (exponentialModel (rho (φ k)) (E (φ k))
            (W (φ k)) (time (φ k)))))) atTop
        (𝓝 (∫ t in 0..β, rTr
          (Matrix.reindex eInf eInf
            (V * blockState C₀lim (τ-C₀lim) * Vᴴ) *
          C149.SpectralGapConcrete.gramSupportProjection
            ((((Matrix.reindex eInf eInf V)ᴴ)⁻¹) *
              ((EInf : Matrix _ _ ℂ) * strictRateProjection rhoInf t *
                (EInf : Matrix _ _ ℂ)ᴴ))))) := by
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
  have hV : IsUnit V := by
    change IsUnit (frame (H := H) (canonicalQubitFrame c))
    rw [canonical_frame_eq]
    exact (native_frame_gram_bounds (H := H) c hc hc1).1
  obtain ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    hφ, he, ht, hraw, hE, hC, hG₀, hG₁,
    hbounds, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap,
    hcompat, hsame⟩ :=
    physical_crossed_same_frame_admissible_subsequence
      A₀ A₁ C₀ τ hA₀ hA₁ hsum hC₀ hτ1 time htime htime1
      α β hα hαβ (canonicalQubitFrame c) hV
  have he' (k : ℕ) : e (φ k) = eInf := he k
  have hrho : Tendsto (rho ∘ φ) atTop (𝓝 rhoInf) := by
    have hcont : Continuous (fun f : (H ⊕ H) → ℝ => f ∘ eInf.symm) := by
      apply continuous_pi
      intro i
      exact continuous_apply (eInf.symm i)
    have h := (hcont.tendsto (rhoInf ∘ eInf)).comp hraw
    have heq : (fun k => raw (φ k) ∘ eInf.symm) = rho ∘ φ := by
      funext k
      change raw (φ k) ∘ eInf.symm = raw (φ k) ∘ (e (φ k)).symm
      rw [he' k]
    have hlim : (rhoInf ∘ eInf) ∘ eInf.symm = rhoInf := by
      funext i
      simp [Function.comp_apply]
    change Tendsto (fun k => raw (φ k) ∘ eInf.symm) atTop
      (𝓝 ((rhoInf ∘ eInf) ∘ eInf.symm)) at h
    rw [heq, hlim] at h
    exact h
  have hrho_k (k : ℕ) : Antitone (rho (φ k)) := sortedRates_antitone _ _
  have hrhoInf : Antitone rhoInf :=
    antitone_limit_of_sorted_rates (rho ∘ φ) rhoInf hrho_k hrho
  have hrho0 (i) : 0 ≤ rhoInf i := by
    simpa only [Equiv.apply_symm_apply] using (hbounds (eInf.symm i)).1
  have hrhoβ (i) : rhoInf i ≤ β := by
    have h := (hbounds (eInf.symm i)).2
    cases hi : eInf.symm i with
    | inl j =>
        have hindex : eInf (Sum.inl j) = i := by
          simpa only [hi] using eInf.apply_symm_apply i
        have h' : rhoInf i ≤ β := by
          simpa only [hi, Sum.elim_inl, hindex] using h
        exact h'
    | inr j =>
        have hindex : eInf (Sum.inr j) = i := by
          simpa only [hi] using eInf.apply_symm_apply i
        have h' : rhoInf i ≤ α := by
          simpa only [hi, Sum.elim_inr, hindex] using h
        exact h'.trans hαβ
  let WInf := Matrix.reindex eInf eInf V
  have hWeq (k : ℕ) : W (φ k) = WInf := by
    dsimp only [W, WInf]
    rw [he' k]
  have hWlim : Tendsto (fun k => W (φ k)) atTop (𝓝 WInf) := by
    simpa only [hWeq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => WInf) atTop (𝓝 WInf))
  have hWunit (k : ℕ) : IsUnit (W (φ k)) :=
    (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 (e (φ k))).1
  have hWInf : IsUnit WInf :=
    (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 eInf).1
  have hlo (k : ℕ) :
      (1-c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) ≤
        (W (φ k))ᴴ * W (φ k) :=
    (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 (e (φ k))).2.1
  have hhi (k : ℕ) :
      (W (φ k))ᴴ * W (φ k) ≤
      (1+c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) :=
    (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 (e (φ k))).2.2
  have hlog := C149.DRE44.MovingModelLimit.moving_normalized_log_tendsto
    (time ∘ φ) ht (rho ∘ φ) rhoInf (E ∘ φ) EInf (W ∘ φ) WInf
    hrho_k hrhoInf hWunit hWInf (1-c) (1+c)
    (by linarith) (by linarith) hlo hhi hrho hE hWlim
  have hRcont : Continuous (fun B : Matrix H H ℂ =>
      Matrix.reindex eInf eInf
        (V * blockState B (τ-B) * Vᴴ)) := by
    unfold blockState
    fun_prop
  have hR : Tendsto (R ∘ φ) atTop
      (𝓝 (Matrix.reindex eInf eInf
        (V * blockState C₀lim (τ-C₀lim) * Vᴴ))) := by
    have hh := (hRcont.tendsto C₀lim).comp hC
    convert hh using 1
    funext k
    simp only [Function.comp_apply, R, he' k]
  have htrace := C149.DRE44.MovingModelLimit.moving_normalized_log_trace_tendsto
    (time ∘ φ) (rho ∘ φ) (E ∘ φ) (W ∘ φ) (R ∘ φ)
    (rateLayerOperator rhoInf EInf WInf)
    (Matrix.reindex eInf eInf
      (V * blockState C₀lim (τ-C₀lim) * Vᴴ))
    (by simpa only [Function.comp_apply] using hlog) hR
  have hlim : rTr
      (Matrix.reindex eInf eInf
        (V * blockState C₀lim (τ-C₀lim) * Vᴴ) *
          rateLayerOperator rhoInf EInf WInf) =
        ∫ t in 0..β, rTr
          (Matrix.reindex eInf eInf
            (V * blockState C₀lim (τ-C₀lim) * Vᴴ) *
          C149.SpectralGapConcrete.gramSupportProjection
            ((((Matrix.reindex eInf eInf V)ᴴ)⁻¹) *
              ((EInf : Matrix _ _ ℂ) * strictRateProjection rhoInf t *
                (EInf : Matrix _ _ ℂ)ᴴ))) := by
    exact rateLayer_trace_integral rhoInf hrhoInf β hrho0 hrhoβ EInf WInf
      (Matrix.reindex eInf eInf
        (V * blockState C₀lim (τ-C₀lim) * Vᴴ)) hWInf
  refine ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    hφ, hC, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap,
    hcompat, hsame, ?_⟩
  rw [← hlim]
  simpa only [Function.comp_apply] using htrace

end C149.DRE44.MovingTraceIntegral
