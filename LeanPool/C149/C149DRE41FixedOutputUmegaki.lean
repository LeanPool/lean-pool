/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41CappedSpectrum
public import LeanPool.C149.C149DRE41NativeYIntegral
public import LeanPool.C149.C149DRE41InputUmegaki

/-! C149/C003-B native DRE41: the actual noisy-output coefficient at one
fixed physical source witness. Cross entropy is established separately from
full Umegaki entropy. No variable exact-input scale, profile, or optimizer is
asserted. Complex frames and arbitrary noncommuting preparation shapes remain.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.FixedOutputUmegaki
open C149.DRE41.PhysicalWitness C149.DRE41.InputUmegaki
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalOutputLog
open C149.DRE41.SortedOutputLog C149.DRE41.CappedSpectrum
open C149.DRE41.NativeYIntegral
open C003B.QuantumEntropy C003B.PositiveTrace

variable {H J₀ J₁ : Type*}
  [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

/-- Exactly the eventual preparation assumptions (41.N), with the PSD and
trace-one conditions that make the two preparations quantum states. -/
def SourceNoise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ᶠ T : ℝ in atTop,
    (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
    trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
    (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
    (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
    ‖σ₀ T-purePreparation (canonicalQubitFrame c) 0‖ ≤ K*Real.exp (-T*α) ∧
    ‖σ₁ T-purePreparation (canonicalQubitFrame c) 1‖ ≤ K*Real.exp (-T*β)

/-- The literal (41.10) reference passed through the physical noisy channel. -/
def physicalOutput (S τ : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (T : ℝ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  let A₀ := actualReference₀ S U₀ U₁ γ₀ γ₁ T
  preparedOutput (σ₀ T) (σ₁ T) A₀ (τ-A₀)

/-- The source's faithful T^-2 comparison passed through the same channel. -/
def comparisonOutput (τ C₀ : Matrix H H ℂ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (T : ℝ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  preparedOutput (σ₀ T) (σ₁ T)
    (regularizedBlock τ C₀ (comparisonNoise T))
    (regularizedBlock τ (τ-C₀) (comparisonNoise T))

/-- Native Y for the actual crossed-capped full generators, including all
ordinary complementary zero modes. -/
def nativeY (τ C₀ : Matrix H H ℂ) (c : ℝ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β : ℝ) : ℝ :=
  C149.DRE43ThresholdSupport.physicalRateOutput C₀ (τ-C₀) c β
    (cappedGeneratorHermitian U₀ γ₀ β).eigenvectorUnitary
    (cappedGeneratorHermitian U₁ γ₁ α).eigenvectorUnitary
    (cappedGeneratorHermitian U₀ γ₀ β).eigenvalues
    (cappedGeneratorHermitian U₁ γ₁ α).eigenvalues

/-- An exponentially small norm error gives the literal pure-preparation
limit; no smoothness or common noise shape is required. -/
theorem preparation_tendsto (σ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin 2) (Fin 2) ℂ) {α K : ℝ} (hα : 0 < α)
    (hbound : ∀ᶠ T : ℝ in atTop, ‖σ T - P‖ ≤ K * Real.exp (-T * α)) :
    Tendsto σ atTop (𝓝 P) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun T : ℝ => K*Real.exp (-T*α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hα)).const_mul K
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound he

omit [Fintype H] [DecidableEq H] [Nonempty H] in
theorem regularizedBlock_tendsto (τ C : Matrix H H ℂ) :
    Tendsto (fun T => regularizedBlock τ C (comparisonNoise T)) atTop (𝓝 C) := by
  have h₁ := ((tendsto_const_nhds (x:=(1:ℝ))).sub comparisonNoise_tendsto).smul
    (tendsto_const_nhds (x:=C))
  have h₂ := (comparisonNoise_tendsto.div_const 2).smul
    (tendsto_const_nhds (x:=τ))
  simpa [regularizedBlock] using h₁.add h₂

omit [Fintype H] [DecidableEq H] [Nonempty H] in
/-- Tensor preparation is continuous in both the qubit and helper block. -/
theorem lift_tendsto {σ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A : ℝ → Matrix H H ℂ} {P : Matrix (Fin 2) (Fin 2) ℂ}
    {C : Matrix H H ℂ} (hσ : Tendsto σ atTop (𝓝 P))
    (hA : Tendsto A atTop (𝓝 C)) :
    Tendsto (fun T => lift (σ T) (A T)) atTop (𝓝 (lift P C)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (hσ.apply_nhds (coordinate i).1 |>.apply_nhds (coordinate j).1).mul
    (hA.apply_nhds (coordinate i).2 |>.apply_nhds (coordinate j).2)

omit [Nonempty H] in
/-- The physical moving comparison converges to the exact pure-output
congruence, retaining every helper coherence. -/
theorem comparisonOutput_tendsto (τ C₀ : Matrix H H ℂ)
    (c α β κ K : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁) :
    Tendsto (comparisonOutput τ C₀ σ₀ σ₁) atTop
      (𝓝 (C149.PhysicalHS.cqVectors c *
        C149.PhysicalHS.reference C₀ (τ-C₀) * (C149.PhysicalHS.cqVectors c)ᴴ)) := by
  have h₀ := preparation_tendsto σ₀ (purePreparation (canonicalQubitFrame c) 0) hα
    (hnoise.mono fun _ h => h.2.2.2.2.2.2.1)
  have h₁ := preparation_tendsto σ₁ (purePreparation (canonicalQubitFrame c) 1) hβ
    (hnoise.mono fun _ h => h.2.2.2.2.2.2.2)
  have hlim := (lift_tendsto h₀ (regularizedBlock_tendsto τ C₀)).add
    (lift_tendsto h₁ (regularizedBlock_tendsto τ (τ-C₀)))
  change Tendsto (comparisonOutput τ C₀ σ₀ σ₁) atTop
    (𝓝 (preparedOutput (purePreparation (canonicalQubitFrame c) 0)
      (purePreparation (canonicalQubitFrame c) 1) C₀ (τ-C₀))) at hlim
  rw [preparedOutput_pure, canonical_frame_eq] at hlim
  exact hlim

/-- The actual noisy physical reference has the capped model's operator-log
limit. The two output matrices need not commute. -/
theorem physicalOutput_normalized_log
    {S τ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K m M : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hnoise : SourceNoise c α β κ K σ₀ σ₁) :
    Tendsto (fun T => (-(T⁻¹)) • CFC.log
      (physicalOutput S τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T)) atTop
      (𝓝 (cappedLayerOperator c U₀ U₁ γ₀ γ₁ α β)) := by
  have hmodel := cappedOutputModel_normalized_log_tendsto c hc hc1
    U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β
  have hdiff := physical_capped_normalized_log_difference γ₀ γ₁ hγ₀ hγ₁ σ₀ σ₁
    (canonicalQubitFrame_isUnit hc hc1) hα (hα.trans_le hαβ) hαβ hκ hK hm hM
    hS hSS hτ hU₀ hU₁ hcompat hfloor hceil hnoise
  have hsum := hmodel.add hdiff
  simp only [add_zero] at hsum
  convert hsum using 1
  funext T
  dsimp only [physicalOutput]
  module

/-- Actual normalized physical output cross entropy is native Y, for the
literal source fixed witness and its faithful T^-2 comparison. All full-rate
spectrum bounds are discharged from isometric frames and positive raw rates. -/
theorem physicalOutput_crossEntropy
    {S τ C₀ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K m M : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (_hC₀ : C₀.PosSemidef) (_hC₁ : C₀ ≤ τ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁) :
    Tendsto (fun T => -(trace (comparisonOutput τ C₀ σ₀ σ₁ T *
      CFC.log (physicalOutput S τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T))).re / T)
      atTop (𝓝 (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β)) := by
  obtain ⟨hlo,hhi⟩ := capped_full_rates_bounds U₀ U₁ hU₀ hU₁ γ₀ γ₁
    (fun j => (hγ₀ j).le) (fun j => (hγ₁ j).le) α β hα.le hαβ
  have hlog := physicalOutput_normalized_log γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁
    hα hαβ hκ hK hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil hnoise
  have hlim := trace_pairing_tendsto
    (physicalOutput S τ U₀ U₁ γ₀ γ₁ σ₀ σ₁)
    (comparisonOutput τ C₀ σ₀ σ₁) _ _
    (comparisonOutput_tendsto τ C₀ c α β κ K hα (hα.trans_le hαβ) σ₀ σ₁ hnoise) hlog
  have hy := cappedLayer_physicalRateOutput C₀ (τ-C₀) c hc.le hc1
    U₀ U₁ γ₀ γ₁ α β hlo hhi
  change (trace ((C149.PhysicalHS.cqVectors c *
      C149.PhysicalHS.reference C₀ (τ-C₀) * (C149.PhysicalHS.cqVectors c)ᴴ) *
      cappedLayerOperator c U₀ U₁ γ₀ γ₁ α β)).re =
      nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β at hy
  rw [hy] at hlim
  convert hlim using 1
  funext T
  simp only [Matrix.mul_smul, trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    div_eq_mul_inv]
  ring

omit [Nonempty H] in
/-- Singular-safe self entropy is continuous for an eventually Hermitian
family; values outside an eventual physical region do not matter. -/
theorem entropy_trace_tendsto_eventually
    {A : ℝ → Matrix (H ⊕ H) (H ⊕ H) ℂ}
    {A₀ : Matrix (H ⊕ H) (H ⊕ H) ℂ}
    (hA : Tendsto A atTop (𝓝 A₀))
    (hH : ∀ᶠ T : ℝ in atTop, (A T).IsHermitian) (hH₀ : A₀.IsHermitian) :
    Tendsto (fun T => (trace (A T*CFC.log (A T))).re) atTop
      (𝓝 (trace (A₀*CFC.log A₀)).re) := by
  classical
  let B (T : ℝ) := if (A T).IsHermitian then A T else A₀
  have heq : B =ᶠ[atTop] A := hH.mono fun T h => by simp [B,h]
  have hB : Tendsto B atTop (𝓝 A₀) := hA.congr' heq.symm
  have hBH (T : ℝ) : (B T).IsHermitian := by
    dsimp only [B]
    split_ifs with h
    · exact h
    · exact hH₀
  exact (C149.GraphEntropyExpansion.tendsto_entropy_trace hB hBH hH₀).congr'
    (heq.mono fun T h => by rw [h])

omit [Fintype H] [DecidableEq H] [Nonempty H] in
private theorem lift_isHermitian {σ : Matrix (Fin 2) (Fin 2) ℂ}
    {A : Matrix H H ℂ} (hσ : σ.IsHermitian) (hA : A.IsHermitian) :
    (lift σ A).IsHermitian := by
  change (lift σ A)ᴴ = lift σ A
  simp only [lift, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    hσ.eq,hA.eq]

omit [Nonempty H] in
/-- The output comparison's self entropy is bounded at fixed dimension and
therefore vanishes after division by T, including singular limiting comparisons. -/
theorem comparisonOutput_selfEntropy_normalized {τ C₀ : Matrix H H ℂ}
    (hτ : τ.IsHermitian) (hC₀ : C₀.IsHermitian)
    (c α β κ K : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁) :
    Tendsto (fun T => (trace (comparisonOutput τ C₀ σ₀ σ₁ T *
      CFC.log (comparisonOutput τ C₀ σ₀ σ₁ T))).re / T) atTop (𝓝 0) := by
  have hherm : ∀ᶠ T : ℝ in atTop,
      (comparisonOutput τ C₀ σ₀ σ₁ T).IsHermitian := by
    filter_upwards [hnoise] with T hn
    have hr (C : Matrix H H ℂ) (hC : C.IsHermitian) :
        (regularizedBlock τ C (comparisonNoise T)).IsHermitian :=
      (hC.smul (IsSelfAdjoint.all _)).add (hτ.smul (IsSelfAdjoint.all _))
    exact (lift_isHermitian hn.1.isHermitian (hr C₀ hC₀)).add
      (lift_isHermitian hn.2.1.isHermitian (hr (τ-C₀) (hτ.sub hC₀)))
  have hlim := comparisonOutput_tendsto τ C₀ c α β κ K hα hβ σ₀ σ₁ hnoise
  have hlimH : (C149.PhysicalHS.cqVectors c *
      C149.PhysicalHS.reference C₀ (τ-C₀) * (C149.PhysicalHS.cqVectors c)ᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose _ (hC₀.fromBlocks (by simp) (hτ.sub hC₀))
  exact (entropy_trace_tendsto_eventually hlim hherm hlimH).div_atTop tendsto_id

/-- Full actual noisy output Umegaki coefficient at the fixed source witness.
This adds the now-proved zero normalized self entropy to the separate physical
cross-entropy theorem. No commutation assumption is introduced. -/
theorem physicalOutput_Umegaki
    {S τ C₀ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K m M : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁) :
    Tendsto (fun T => quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
      (physicalOutput S τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T) / T)
      atTop (𝓝 (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β)) := by
  have hself := comparisonOutput_selfEntropy_normalized hτ.isHermitian hC₀.isHermitian
    c α β κ K hα (hα.trans_le hαβ) σ₀ σ₁ hnoise
  have hcross := physicalOutput_crossEntropy γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁
    hα hαβ hκ hK hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil hC₀ hC₁ hnoise
  have hsum := hself.add hcross
  simp only [zero_add] at hsum
  convert hsum using 1
  funext T
  simp only [quantumRelEntropy, matrixLog, CFC.log, C003B.PositiveTrace.rTr,
    Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

omit [DecidableEq H] [Nonempty H] in
/-- Trace preservation of the literal qubit/helper preparation map. -/
theorem preparedOutput_trace (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (A₀ A₁ : Matrix H H ℂ) (ht₀ : trace σ₀ = 1) (ht₁ : trace σ₁ = 1) :
    trace (preparedOutput σ₀ σ₁ A₀ A₁) = trace (A₀+A₁) := by
  have htrace (σ : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix H H ℂ) :
      trace (lift σ A) = trace σ * trace A := by
    simp [lift, trace, Matrix.diag, Matrix.kroneckerMap_apply,
      Fintype.sum_sum_type, coordinate, Fin.sum_univ_two, add_mul, Finset.mul_sum,
      Finset.sum_add_distrib]
  rw [preparedOutput, trace_add, htrace, htrace, ht₀, ht₁, one_mul, one_mul, trace_add]

omit [Fintype H] [DecidableEq H] [Nonempty H] in
/-- Any two positive scalar preparation floors make the output faithful for
positive helper blocks with faithful total marginal. -/
theorem preparedOutput_posDef {τ A₀ A₁ : Matrix H H ℂ}
    (hτ : τ.PosDef) (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hsum : A₀ + A₁ = τ) {σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ}
    {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hf₀ : δ₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀)
    (hf₁ : δ₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁) :
    (preparedOutput σ₀ σ₁ A₀ A₁).PosDef := by
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have h₀ : δ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ :=
    (real_scalar_mono Matrix.PosSemidef.one (min_le_left δ₀ δ₁)).trans hf₀
  have h₁ : δ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ :=
    (real_scalar_mono Matrix.PosSemidef.one (min_le_right δ₀ δ₁)).trans hf₁
  have hlo := add_le_add (lift_left_mono h₀ hA₀) (lift_left_mono h₁ hA₁)
  rw [lift_left_smul, lift_left_smul, ← smul_add, ← lift_right_add, hsum] at hlo
  have hcoord : Function.Injective (coordinate : H ⊕ H → Fin 2 × H) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [coordinate]
  have hbase : (lift (1 : Matrix (Fin 2) (Fin 2) ℂ) τ).PosDef :=
    (Matrix.PosDef.one.kronecker hτ).submatrix hcoord
  change (preparedOutput σ₀ σ₁ A₀ A₁ -
    δ • lift (1 : Matrix (Fin 2) (Fin 2) ℂ) τ).PosSemidef at hlo
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hlo (hbase.smul hδ)

/-- Native fixed-witness output theorem for an arbitrary faithful trace-one
helper, with its actual CFC square root and derived helper eigenvalue bounds.
Both input witnesses have exact marginal tau; both physical noisy outputs are
eventually faithful density matrices; their full output Umegaki coefficient is
the literal native crossed-capped Y. -/
theorem source_physicalOutput_Umegaki
    {τ C₀ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hτ : τ.PosDef) (htrace : trace τ = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁) :
    (∀ᶠ T : ℝ in atTop,
      FaithfulWithMarginal (comparisonState τ C₀ T) τ ∧
      FaithfulWithMarginal (physicalState (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ T) τ ∧
      (comparisonOutput τ C₀ σ₀ σ₁ T).PosDef ∧
      trace (comparisonOutput τ C₀ σ₀ σ₁ T)=1 ∧
      (physicalOutput (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T).PosDef ∧
      trace (physicalOutput (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T)=1) ∧
    Tendsto (fun T => quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
      (physicalOutput (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T) / T)
      atTop (𝓝 (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β)) := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds hτ
  have hM : 0 < M := hm.trans_le hmM
  have hS : (CFC.sqrt τ).IsHermitian := (CFC.sqrt_nonneg τ).posSemidef.isHermitian
  have hSS : CFC.sqrt τ * CFC.sqrt τ = τ := by
    simpa only [pow_two] using CFC.sq_sqrt τ hτ.posSemidef.nonneg
  have hin := (source_physicalInput_Umegaki γ₀ γ₁ hγ₀ hγ₁ hτ htrace
    hU₀ hU₁ hcompat hC₀ hC₁).1
  obtain ⟨L,hL,U,hU,horder⟩ := physical_capped_eventually γ₀ γ₁ hγ₀ hγ₁ σ₀ σ₁
    (canonicalQubitFrame_isUnit hc hc1) hα (hα.trans_le hαβ) hαβ hκ hK hm hM
    hS hSS hτ hU₀ hU₁ hcompat hfloor hceil hnoise
  refine ⟨?_, physicalOutput_Umegaki γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁ hα hαβ hκ hK
    hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil hC₀ hC₁ hnoise⟩
  filter_upwards [hin,horder,hnoise,comparisonNoise_eventually] with T hi ho hn hη
  have hr := faithfulComparisonRegularization hτ htrace hC₀.nonneg hC₁ hη.1 hη.2
  have hcOut : (comparisonOutput τ C₀ σ₀ σ₁ T).PosDef :=
    preparedOutput_posDef hτ hr.1.posSemidef hr.2.1.posSemidef hr.2.2.1
      (mul_pos hκ (Real.exp_pos _)) (mul_pos hκ (Real.exp_pos _))
      hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hpOut : (physicalOutput (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T).PosDef :=
    (((cappedOutputModel_posDef (canonicalQubitFrame c)
      (canonicalQubitFrame_isUnit hc hc1) U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β T).smul hL
      ).isStrictlyPositive.of_le ho.1).posDef
  refine ⟨hi.1,hi.2,hcOut,?_,hpOut,?_⟩
  · rw [comparisonOutput,preparedOutput_trace _ _ _ _ hn.2.2.1 hn.2.2.2.1,
      hr.2.2.1,htrace]
  · rw [physicalOutput,preparedOutput_trace _ _ _ _ hn.2.2.1 hn.2.2.2.1]
    simpa only [add_sub_cancel] using htrace

end C149.DRE41.FixedOutputUmegaki
