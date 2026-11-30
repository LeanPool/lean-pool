/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingTraceNativeY
public import LeanPool.C149.C149MovingPhysicalOutput

/-! C149/C003-B DRE41–44: actual moving noisy comparison/reference trace.
The same physical extraction yields native Y, with explicit source noise,
faithful fixed helper bounds and comparison admissibility. This is the
cross-entropy coefficient; an output Umegaki/profile theorem is separate. -/

@[expose] public section


noncomputable section
open Matrix Filter MeasureTheory Unitary
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingNoisyTraceNativeY
open C003B.BlockGap C003B.QuantumEntropy
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE41.SortedOutputLog C149.DRE41.OutputLog
open C149.DRE41.NativeYIntegral C149.DRE41.NativeSupport
open C149.DRE41.TwoLabelFixedModel C149.DRE41.RateLayerIntegral
open C149.DRE43ThresholdSupport
open C149.DRE44.PhysicalCrossedExtraction
open C149.DRE44.PhysicalSortedModelJoin C149.DRE44.SameFrameGeneratorJoin
open C149.DRE44.MovingTraceNativeY C149.DRE44.NativeYTraceJoin
open C149.ClippedInputCost

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The preparations converge to the pure outputs and the crossed floors
approximate the noisy reference logarithm after normalization by time. -/
private theorem noisy_preparation_and_log_limits
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K m M : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame c) 0‖ ≤
        K * Real.exp (-time k * α) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame c) 1‖ ≤
        K * Real.exp (-time k * β)) :
    let V := frame (H := H) (canonicalQubitFrame c)
    let B k := V * blockState (additiveFloor (A₀ k) β (time k))
      (additiveFloor (A₁ k) α (time k)) * Vᴴ
    let N k := preparedOutput (σ₀ k) (σ₁ k) (A₀ k) (A₁ k)
    Tendsto σ₀ atTop (𝓝 (purePreparation (canonicalQubitFrame c) 0)) ∧
      Tendsto σ₁ atTop (𝓝 (purePreparation (canonicalQubitFrame c) 1)) ∧
      Tendsto (fun k => (-(time k)⁻¹) • (CFC.log (N k) - CFC.log (B k)))
        atTop (𝓝 0) := by
  let V := frame (H := H) (canonicalQubitFrame c)
  let B k := V * blockState (additiveFloor (A₀ k) β (time k))
    (additiveFloor (A₁ k) α (time k)) * Vᴴ
  let N k := preparedOutput (σ₀ k) (σ₁ k) (A₀ k) (A₁ k)
  have hδ (b : ℝ) (hb : 0 < b) :
      Tendsto (fun k => Real.exp (-time k*b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (htime.atTop_mul_const hb)
  have hδ₀ := hδ α hα
  have hδ₁ := hδ β (hα.trans_le hαβ)
  have hσ₀ : Tendsto σ₀ atTop (𝓝 (purePreparation (canonicalQubitFrame c) 0)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hnoise.mono fun k hd => hd.2.2.2.2.2.2.1)
      (by simpa only [mul_zero] using hδ₀.const_mul K)
  have hσ₁ : Tendsto σ₁ atTop (𝓝 (purePreparation (canonicalQubitFrame c) 1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hnoise.mono fun k hd => hd.2.2.2.2.2.2.2)
      (by simpa only [mul_zero] using hδ₁.const_mul K)
  obtain ⟨lo, _, hi, _, herr⟩ :=
    C149.DRE44.MovingPhysicalOutput.uniform_physical_noisy_log_error
      (canonicalQubitFrame c) (canonicalQubitFrame_isUnit hc hc1) τ
      hκ hK hm hM hfloor hceil
  have hd₀ : ∀ᶠ k : ℕ in atTop, Real.exp (-time k*α) ≤ 1/2 :=
    (hδ₀.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ h => h.le
  have hd₁ : ∀ᶠ k : ℕ in atTop, Real.exp (-time k*β) ≤ 1/2 :=
    (hδ₁.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ h => h.le
  have herr_norm : ∀ᶠ k : ℕ in atTop,
      ‖(-(time k)⁻¹) • (CFC.log (N k)-CFC.log (B k))‖ ≤
        (|Real.log lo|+|Real.log hi|)/time k := by
    filter_upwards [hnoise, hd₀, hd₁] with k hn hd0 hd1
    rcases hn with ⟨hs0,hs1,_,_,hf0,hf1,hn0,hn1⟩
    have hh := herr (A₀ k) (A₁ k) (σ₀ k) (σ₁ k)
      (Real.exp (-time k*α)) (Real.exp (-time k*β))
      (hA₀ k) (hA₁ k) (hsum k) hs0 hs1
      (Real.exp_pos _) (Real.exp_pos _) hd0 hd1 hf0 hf1 hn0 hn1
    have hexp (b : ℝ) : Real.exp (-time k*b) = Real.exp (-b*time k) := by
      congr 1
      ring
    rw [hexp α, hexp β] at hh
    change ‖CFC.log (N k)-CFC.log (B k)‖ ≤ |Real.log lo|+|Real.log hi| at hh
    have htpos : 0 < time k := by linarith [htime1 k]
    calc
      ‖(-(time k)⁻¹) • (CFC.log (N k)-CFC.log (B k))‖ =
          (time k)⁻¹ * ‖CFC.log (N k)-CFC.log (B k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos htpos]
      _ ≤ (time k)⁻¹ * (|Real.log lo|+|Real.log hi|) :=
        mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr htpos.le)
      _ = (|Real.log lo|+|Real.log hi|)/time k := by ring
  have herr_zero : Tendsto (fun k => (-(time k)⁻¹) •
      (CFC.log (N k)-CFC.log (B k))) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hcst : Tendsto (fun k => (|Real.log lo|+|Real.log hi|)/time k) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp htime).const_mul (|Real.log lo|+|Real.log hi|)
    simpa only [sub_zero] using squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) herr_norm hcst
  exact ⟨hσ₀, hσ₁, herr_zero⟩

/-- Under the source eventual noisy-preparation bounds, the actual noisy
comparison/reference cross-entropy coefficient has a physical subsequential
native Y limit. The comparison and reference blocks both move; the original
reference may be singular before the positive crossed floors. The output
comparison here is the actual noisy output, retaining its helper coherences.
No output/profile limit is assumed. -/
theorem physical_moving_noisy_trace_native_Y
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1) (_hτtrace : Matrix.trace τ = 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K m M : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame c) 0‖ ≤
        K * Real.exp (-time k * α) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame c) 1‖ ≤
        K * Real.exp (-time k * β)) :
    ∃ (φ : ℕ → ℕ) (C₀lim G₀ G₁ : Matrix H H ℂ)
      (F₀ F₁ : Matrix.unitaryGroup H ℂ) (gamma₀ gamma₁ : H → ℝ),
      StrictMono φ ∧ Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      0 ≤ C₀lim ∧ C₀lim ≤ τ ∧
      Tendsto (fun k => C149.DRE44.RawRateAdmissibility.rawGenerator
        (A₀ (φ k)) β (time (φ k))) atTop (𝓝 G₀) ∧
      Tendsto (fun k => C149.DRE44.RawRateAdmissibility.rawGenerator
        (A₁ (φ k)) α (time (φ k))) atTop (𝓝 G₁) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix H H ℂ) ∧
      G₀ * τ * G₁ = 0 ∧
      G₀ = spectralState F₀ gamma₀ ∧ G₁ = spectralState F₁ gamma₁ ∧
      (∀ i, 0 ≤ gamma₀ i ∧ gamma₀ i ≤ β) ∧
      (∀ i, 0 ≤ gamma₁ i ∧ gamma₁ i ≤ α) ∧
      Tendsto (fun k => rTr
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (C₀ (φ k)) (τ-C₀ (φ k)) *
          ((-((time (φ k))⁻¹)) • CFC.log
            (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (A₀ (φ k)) (A₁ (φ k))))))
        atTop (𝓝 (physicalRateOutput C₀lim (τ-C₀lim) c β F₀ F₁ gamma₀ gamma₁)) := by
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
      α β hα.le hαβ (canonicalQubitFrame c) hV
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
  let B k := V * blockState (additiveFloor (A₀ k) β (time k))
    (additiveFloor (A₁ k) α (time k)) * Vᴴ
  let N k := preparedOutput (σ₀ k) (σ₁ k) (A₀ k) (A₁ k)
  have hBherm (k : ℕ) : (B k).IsHermitian := by
    have hblocks := block_posSemidef (additive_floor_posDef (hA₀ k) β (time k)).posSemidef
      (additive_floor_posDef (hA₁ k) α (time k)).posSemidef
    exact (hblocks.mul_mul_conjTranspose_same V).isHermitian
  have hBmodel (k : ℕ) : Matrix.reindex (e k) (e k) (B k) =
      exponentialModel (rho k) (E k) (W k) (time k) := by
    exact C149.DRE44.MovingCrossedSpectrum.crossed_floor_sorted_model
      (canonicalQubitFrame c) (A₀ k) (A₁ k) (hA₀ k) (hA₁ k)
      α β (time k) (by linarith [htime1 k])
  let L := rateLayerOperator rhoInf EInf WInf
  let Lphys := Matrix.reindex eInf.symm eInf.symm L
  have hBlog : Tendsto (fun k => (-((time (φ k))⁻¹)) • CFC.log (B (φ k)))
      atTop (𝓝 Lphys) := by
    have hcont : Continuous (Matrix.reindex eInf.symm eInf.symm :
        Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
          (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ → Matrix (H ⊕ H) (H ⊕ H) ℂ) :=
      continuous_id.matrix_submatrix eInf eInf
    have hb := (hcont.tendsto L).comp hlog
    convert hb using 1
    funext k
    dsimp only [Function.comp_apply]
    rw [← hBmodel (φ k), he' k]
    simp only [CFC.log, C149.DRE41.PhysicalOutputLog.cfc_reindex eInf Real.log (hBherm (φ k))]
    ext i j
    simp [Matrix.reindex_apply]
  obtain ⟨hσ₀, hσ₁, herr_zero⟩ :=
    noisy_preparation_and_log_limits A₀ A₁ τ hA₀ hA₁ hsum time htime htime1
      α β hα hαβ c hc hc1 κ K m M hκ hK hm hM hfloor hceil σ₀ σ₁ hnoise
  change Tendsto (fun k => (-(time k)⁻¹) • (CFC.log (N k) - CFC.log (B k)))
    atTop (𝓝 0) at herr_zero
  have hNlog : Tendsto (fun k => (-((time (φ k))⁻¹)) • CFC.log (N (φ k)))
      atTop (𝓝 Lphys) := by
    have hh := hBlog.add (herr_zero.comp hφ.tendsto_atTop)
    have heq (k : ℕ) : (-((time (φ k))⁻¹)) • CFC.log (B (φ k)) +
        (-(time (φ k))⁻¹) • (CFC.log (N (φ k))-CFC.log (B (φ k))) =
        (-((time (φ k))⁻¹)) • CFC.log (N (φ k)) := by module
    simpa only [Function.comp_apply, add_zero, heq] using hh
  have hCnonneg : 0 ≤ C₀lim :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hC (fun k => (hC₀ (φ k)).1.nonneg)
  have hCcap : C₀lim ≤ τ :=
    le_of_tendsto_of_tendsto' hC tendsto_const_nhds (fun k => (hC₀ (φ k)).2)
  have hlift (s : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (D : ℕ → Matrix H H ℂ)
      (sInf : Matrix (Fin 2) (Fin 2) ℂ) (DInf : Matrix H H ℂ)
      (hs : Tendsto s atTop (𝓝 sInf)) (hD : Tendsto D atTop (𝓝 DInf)) :
      Tendsto (fun k => lift (s k) (D k)) atTop (𝓝 (lift sInf DInf)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (hs.apply_nhds (coordinate i).1 |>.apply_nhds (coordinate j).1).mul
      (hD.apply_nhds (coordinate i).2 |>.apply_nhds (coordinate j).2)
  have hNC : Tendsto (fun k => preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
      (C₀ (φ k)) (τ-C₀ (φ k))) atTop
      (𝓝 (V * blockState C₀lim (τ-C₀lim) * Vᴴ)) := by
    have hh := (hlift (σ₀ ∘ φ) (C₀ ∘ φ)
      (purePreparation (canonicalQubitFrame c) 0) C₀lim
      (hσ₀.comp hφ.tendsto_atTop) hC).add
      (hlift (σ₁ ∘ φ) (fun k => τ-C₀ (φ k))
        (purePreparation (canonicalQubitFrame c) 1) (τ-C₀lim)
        (hσ₁.comp hφ.tendsto_atTop) (tendsto_const_nhds.sub hC))
    change Tendsto (fun k => preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
      (C₀ (φ k)) (τ-C₀ (φ k))) atTop
      (𝓝 (preparedOutput (purePreparation (canonicalQubitFrame c) 0)
        (purePreparation (canonicalQubitFrame c) 1) C₀lim (τ-C₀lim))) at hh
    rw [preparedOutput_pure] at hh
    exact hh
  have htrace := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto
    ((V * blockState C₀lim (τ-C₀lim) * Vᴴ) * Lphys)).comp (hNC.mul hNlog)
  have htr_reindex : rTr ((V * blockState C₀lim (τ-C₀lim) * Vᴴ) * Lphys) =
      rTr (Matrix.reindex eInf eInf (V * blockState C₀lim (τ-C₀lim) * Vᴴ) * L) := by
    change C003B.PositiveTrace.rTr _ = C003B.PositiveTrace.rTr _
    rw [← C149.DRE26SpectralTransport.rTr_reindex eInf]
    have hmul : Matrix.reindex eInf eInf
        ((V * blockState C₀lim (τ-C₀lim) * Vᴴ) * Lphys) =
        Matrix.reindex eInf eInf (V * blockState C₀lim (τ-C₀lim) * Vᴴ) *
          Matrix.reindex eInf eInf Lphys :=
      map_mul (Matrix.reindexAlgEquiv ℂ ℂ eInf) _ _
    rw [hmul]
    have hback : Matrix.reindex eInf eInf Lphys = L := by
      ext i j
      simp [Lphys, Matrix.reindex_apply]
    rw [hback]
  let hpsd₀ : G₀.PosSemidef := hG₀nonneg.posSemidef
  let hpsd₁ : G₁.PosSemidef := hG₁nonneg.posSemidef
  let F₀ := hpsd₀.isHermitian.eigenvectorUnitary
  let F₁ := hpsd₁.isHermitian.eigenvectorUnitary
  let gamma₀ := hpsd₀.isHermitian.eigenvalues
  let gamma₁ := hpsd₁.isHermitian.eigenvalues
  obtain ⟨hspec₀,hγ₀lo,hγ₀hi⟩ := bounded_generator_spectral G₀ β hG₀nonneg hG₀cap
  obtain ⟨hspec₁,hγ₁lo,hγ₁hi⟩ := bounded_generator_spectral G₁ α hG₁nonneg hG₁cap
  have hint := rateLayer_trace_integral rhoInf hrhoInf β hrho0 hrhoβ EInf WInf
    (Matrix.reindex eInf eInf (V * blockState C₀lim (τ-C₀lim) * Vᴴ)) hWInf
  have hY := sorted_threshold_integral_eq_native_Y eInf rhoInf EInf
    G₀ G₁ F₀ F₁ gamma₀ gamma₁ hsame hspec₀ hspec₁
    C₀lim (τ-C₀lim) c β hc.le hc1
    hγ₀lo hγ₁lo hγ₀hi (fun i => (hγ₁hi i).trans hαβ)
  have hvalue : rTr ((V * blockState C₀lim (τ-C₀lim) * Vᴴ) * Lphys) =
      physicalRateOutput C₀lim (τ-C₀lim) c β F₀ F₁ gamma₀ gamma₁ := by
    rw [htr_reindex]
    exact hint.trans (by simpa only [V, WInf, canonical_frame_eq, blockState,
      C149.PhysicalHS.reference] using hY)
  refine ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,
    (fun i => ⟨hγ₀lo i,hγ₀hi i⟩),(fun i => ⟨hγ₁lo i,hγ₁hi i⟩),?_⟩
  rw [← hvalue]
  exact htrace

end C149.DRE44.MovingNoisyTraceNativeY
