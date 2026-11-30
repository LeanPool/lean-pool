/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingNoisyTraceNativeY
public import LeanPool.C149.C149DRE41FixedOutputUmegaki

/-! C149/C003-B DRE41–44: the actual moving noisy output Umegaki coefficient.
On the same physical subsequence, comparison self entropy is continuous at its
possibly singular limit and is zero after normalization. Both noisy outputs
are eventually faithful trace-one matrices. Consequently the literal CFC trace
formula is ordinary finite Umegaki divergence there, with full reference support.
No input-cost limit, profile, optimizer, or all-input theorem is assumed or proved. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingOutputUmegaki
open C003B.BlockGap C003B.QuantumEntropy
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE41.FixedOutputUmegaki
open C149.DRE43ThresholdSupport
open C149.DRE44.MovingNoisyTraceNativeY

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Fintype H] [DecidableEq H] [Nonempty H] in
private theorem lift_isHermitian {σ : Matrix (Fin 2) (Fin 2) ℂ}
    {A : Matrix H H ℂ} (hσ : σ.IsHermitian) (hA : A.IsHermitian) :
    (lift σ A).IsHermitian := by
  change (lift σ A)ᴴ = lift σ A
  simp only [lift, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    hσ.eq,hA.eq]

omit [Fintype H] [DecidableEq H] [Nonempty H] in
private theorem lift_sequence_tendsto
    {σ : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {A : ℕ → Matrix H H ℂ}
    {P : Matrix (Fin 2) (Fin 2) ℂ} {C : Matrix H H ℂ}
    (hσ : Tendsto σ atTop (𝓝 P)) (hA : Tendsto A atTop (𝓝 C)) :
    Tendsto (fun k => lift (σ k) (A k)) atTop (𝓝 (lift P C)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (hσ.apply_nhds (coordinate i).1 |>.apply_nhds (coordinate j).1).mul
    (hA.apply_nhds (coordinate i).2 |>.apply_nhds (coordinate j).2)

omit [Nonempty H] in
/-- The actual comparison output's normalized self entropy vanishes on any
converging physical comparison subsequence. No positive lower bound on the
comparison or its limit is required, and helper coherences are retained. -/
theorem moving_comparison_selfEntropy_normalized
    (τ : Matrix H H ℂ) (C₀ : ℕ → Matrix H H ℂ) (C₀lim : Matrix H H ℂ)
    (hτ : τ.IsHermitian) (hC₀ : ∀ k, (C₀ k).PosSemidef)
    (hC : Tendsto C₀ atTop (𝓝 C₀lim)) (hClim : C₀lim.IsHermitian)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (P₀ P₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (hσ₀ : Tendsto σ₀ atTop (𝓝 P₀)) (hσ₁ : Tendsto σ₁ atTop (𝓝 P₁))
    (hP₀ : P₀.IsHermitian) (hP₁ : P₁.IsHermitian)
    (hσ : ∀ᶠ k : ℕ in atTop, (σ₀ k).IsHermitian ∧ (σ₁ k).IsHermitian) :
    Tendsto (fun k => (trace (preparedOutput (σ₀ k) (σ₁ k) (C₀ k) (τ-C₀ k) *
      CFC.log (preparedOutput (σ₀ k) (σ₁ k) (C₀ k) (τ-C₀ k)))).re / time k)
      atTop (𝓝 0) := by
  classical
  let Q k := preparedOutput (σ₀ k) (σ₁ k) (C₀ k) (τ-C₀ k)
  let Qlim := preparedOutput P₀ P₁ C₀lim (τ-C₀lim)
  have hQ : Tendsto Q atTop (𝓝 Qlim) :=
    (lift_sequence_tendsto hσ₀ hC).add
      (lift_sequence_tendsto hσ₁ (tendsto_const_nhds.sub hC))
  have hQH : ∀ᶠ k : ℕ in atTop, (Q k).IsHermitian := by
    filter_upwards [hσ] with k hs
    exact (lift_isHermitian hs.1 (hC₀ k).isHermitian).add
      (lift_isHermitian hs.2 (hτ.sub (hC₀ k).isHermitian))
  have hlimH : Qlim.IsHermitian :=
    (lift_isHermitian hP₀ hClim).add (lift_isHermitian hP₁ (hτ.sub hClim))
  let B k := if (Q k).IsHermitian then Q k else Qlim
  have heq : B =ᶠ[atTop] Q := hQH.mono fun k h => by simp [B,h]
  have hB : Tendsto B atTop (𝓝 Qlim) := hQ.congr' heq.symm
  have hBH (k : ℕ) : (B k).IsHermitian := by
    dsimp only [B]
    split_ifs with h
    · exact h
    · exact hlimH
  have hent := (C149.GraphEntropyExpansion.tendsto_entropy_trace hB hBH hlimH).congr'
    (heq.mono fun k h => by rw [h])
  exact hent.div_atTop htime

omit [DecidableEq H] [Nonempty H] in
/-- Positive preparation floors and a faithful fixed marginal make both
outputs faithful density matrices, even when all input blocks are singular.
Faithfulness gives the reference full support, so finite-time CFC formulas
have their ordinary Umegaki meaning throughout this eventual region. -/
theorem moving_outputs_eventually_faithful
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ : τ.PosDef) (hτtrace : trace τ = 1)
    (time : ℕ → ℝ) (α β κ : ℝ) (hκ : 0 < κ)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      trace (σ₀ k) = 1 ∧ trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k) :
    ∀ᶠ k : ℕ in atTop,
      (preparedOutput (σ₀ k) (σ₁ k) (C₀ k) (τ-C₀ k)).PosDef ∧
      trace (preparedOutput (σ₀ k) (σ₁ k) (C₀ k) (τ-C₀ k)) = 1 ∧
      (preparedOutput (σ₀ k) (σ₁ k) (A₀ k) (A₁ k)).PosDef ∧
      trace (preparedOutput (σ₀ k) (σ₁ k) (A₀ k) (A₁ k)) = 1 := by
  filter_upwards [hnoise] with k hn
  have hC₁ : (τ-C₀ k).PosSemidef := (sub_nonneg.mpr (hC₀ k).2).posSemidef
  have hCsum : C₀ k + (τ-C₀ k) = τ := add_sub_cancel _ _
  have hδ₀ : 0 < κ*Real.exp (-time k*α) := mul_pos hκ (Real.exp_pos _)
  have hδ₁ : 0 < κ*Real.exp (-time k*β) := mul_pos hκ (Real.exp_pos _)
  refine ⟨preparedOutput_posDef hτ (hC₀ k).1 hC₁ hCsum hδ₀ hδ₁ hn.2.2.1 hn.2.2.2,
    ?_,preparedOutput_posDef hτ (hA₀ k) (hA₁ k) (hsum k) hδ₀ hδ₁ hn.2.2.1 hn.2.2.2,?_⟩
  · rw [preparedOutput_trace _ _ _ _ hn.1 hn.2.1, hCsum, hτtrace]
  · rw [preparedOutput_trace _ _ _ _ hn.1 hn.2.1, hsum k, hτtrace]

/-- Actual noisy output Umegaki divergence converges to native Y on the
same physical moving-pair subsequence as the accepted cross-entropy theorem.
All comparison/reference outputs are eventually faithful trace-one matrices;
only the limiting comparison may be singular. No divergence or profile limit
is among the hypotheses. -/
theorem physical_moving_output_Umegaki_native_Y
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1) (hτtrace : Matrix.trace τ = 1)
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
      (∀ᶠ k : ℕ in atTop,
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (C₀ (φ k)) (τ-C₀ (φ k))).PosDef ∧
        trace (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (C₀ (φ k)) (τ-C₀ (φ k))) = 1 ∧
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (A₀ (φ k)) (A₁ (φ k))).PosDef ∧
        trace (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (A₀ (φ k)) (A₁ (φ k))) = 1) ∧
      Tendsto (fun k => quantumRelEntropy
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (C₀ (φ k)) (τ-C₀ (φ k)))
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k)) (A₀ (φ k)) (A₁ (φ k))) /
          time (φ k)) atTop
        (𝓝 (physicalRateOutput C₀lim (τ-C₀lim) c β F₀ F₁ gamma₀ gamma₁)) := by
  obtain ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hcross⟩ :=
    physical_moving_noisy_trace_native_Y A₀ A₁ C₀ τ hA₀ hA₁ hsum hC₀
      hτ1 hτtrace time htime htime1 α β hα hαβ c hc hc1
      κ K m M hκ hK hm hM hfloor hceil σ₀ σ₁ hnoise
  have hτ : τ.PosDef :=
    (((Matrix.PosDef.one (n := H) (R := ℂ)).smul hm).isStrictlyPositive.of_le hfloor).posDef
  have hf := moving_outputs_eventually_faithful A₀ A₁ C₀ τ hA₀ hA₁ hsum hC₀
    hτ hτtrace time α β κ hκ σ₀ σ₁
    (hnoise.mono fun _ hn => ⟨hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2.1⟩)
  have hδ (b : ℝ) (hb : 0 < b) :
      Tendsto (fun k => Real.exp (-time k*b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (htime.atTop_mul_const hb)
  have hσ₀ : Tendsto σ₀ atTop (𝓝 (purePreparation (canonicalQubitFrame c) 0)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hnoise.mono fun _ hd => hd.2.2.2.2.2.2.1)
      (by simpa only [mul_zero] using (hδ α hα).const_mul K)
  have hσ₁ : Tendsto σ₁ atTop (𝓝 (purePreparation (canonicalQubitFrame c) 1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hnoise.mono fun _ hd => hd.2.2.2.2.2.2.2)
      (by simpa only [mul_zero] using (hδ β (hα.trans_le hαβ)).const_mul K)
  have hσherm : ∀ᶠ k : ℕ in atTop, (σ₀ k).IsHermitian ∧ (σ₁ k).IsHermitian :=
    hnoise.mono fun _ hn => ⟨hn.1.isHermitian,hn.2.1.isHermitian⟩
  have hself := moving_comparison_selfEntropy_normalized τ (C₀ ∘ φ) C₀lim
    hτ.isHermitian (fun k => (hC₀ (φ k)).1) hC hCnonneg.posSemidef.isHermitian
    (time ∘ φ) (htime.comp hφ.tendsto_atTop) (σ₀ ∘ φ) (σ₁ ∘ φ)
    (purePreparation (canonicalQubitFrame c) 0) (purePreparation (canonicalQubitFrame c) 1)
    (hσ₀.comp hφ.tendsto_atTop) (hσ₁.comp hφ.tendsto_atTop)
    (purePreparation_posSemidef _ _).isHermitian (purePreparation_posSemidef _ _).isHermitian
    (hφ.tendsto_atTop.eventually hσherm)
  refine ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,
    hφ.tendsto_atTop.eventually hf,?_⟩
  have hsum := hself.add hcross
  simp only [zero_add] at hsum
  convert hsum using 1
  funext k
  simp only [Function.comp_apply, quantumRelEntropy, matrixLog, CFC.log,
    C003B.PositiveTrace.rTr, C003B.BlockGap.rTr, Matrix.mul_sub, trace_sub, Complex.sub_re,
    Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv]
  ring

end C149.DRE44.MovingOutputUmegaki
