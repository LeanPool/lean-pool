/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41UniformOutputOrder
public import LeanPool.C149.C149DRE41ModelScale

/-! C149/C003-B native DRE41: actual physical output along the same calibrated
raw-rate scale used for exact input. The comparison and channel preparations
are unchanged, and their self-entropy cancels exactly in the transfer. This is
one fixed compatible witness, not the profile optimizer or an all-pairs bound.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.ExactInputOutput
open C149.DRE41.InputSandwich C149.DRE41.PhysicalWitness
open C149.DRE41.InputUmegaki C149.DRE41.ExactInputCalibration
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalOutputLog
open C149.DRE41.FixedOutputUmegaki C149.DRE41.UniformOutputOrder
open C149.DRE41.ModelScale
open C003B.QuantumEntropy C003B.PositiveTrace

variable {H J₀ J₁ : Type*}
  [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

/-- The actual physical normalized logs agree along every h_T tending to one.
No rate of convergence, commutation, or continuity of a spectral basis is used.
The crossed noise caps and the channel preparations are still evaluated at T. -/
theorem physicalOutput_scaled_normalized_log_difference
    {τ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (h : ℝ → ℝ) (hh : Tendsto h atTop (𝓝 1)) :
    Tendsto (fun T => (-(T⁻¹)) •
      (CFC.log (physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T) -
        CFC.log (physicalOutput (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T)))
      atTop (𝓝 0) := by
  let B := fun T => cappedOutputModel (canonicalQubitFrame c) U₀ U₁ γ₀ γ₁ α β T
  let Bh := fun T => cappedOutputModel (canonicalQubitFrame c) U₀ U₁
    (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) α β T
  let N := physicalOutput (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ σ₀ σ₁
  let Nh := fun T => physicalOutput (CFC.sqrt τ) τ U₀ U₁
    (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T
  obtain ⟨L,hL,U,hU,horder⟩ := source_physicalOutput_scaled_capped_eventually
    c hc hc1 hα hαβ hκ hK hτ hU₀ hU₁ hcompat
  have ho := horder γ₀ γ₁ hγ₀ hγ₁ σ₀ σ₁ hnoise
  have hbracket : ∀ᶠ T : ℝ in atTop, h T ∈ Set.Icc (1/2:ℝ) (3/2) := by
    have he := hh.eventually (Ioo_mem_nhds (by norm_num : (1/2:ℝ)<1)
      (by norm_num : (1:ℝ)<3/2))
    exact he.mono fun T hz => ⟨hz.1.le,hz.2.le⟩
  have hoh : ∀ᶠ T : ℝ in atTop, L • Bh T ≤ Nh T ∧ Nh T ≤ U • Bh T := by
    filter_upwards [ho,hbracket] with T hT hb
    exact hT (h T) hb
  have ho1 : ∀ᶠ T : ℝ in atTop, L • B T ≤ N T ∧ N T ≤ U • B T := by
    filter_upwards [ho] with T hT
    have h1 : (1:ℝ) ∈ Set.Icc (1/2:ℝ) (3/2) := by constructor <;> norm_num
    have hp := hT 1 h1
    dsimp only at hp
    have he₀ : scaledRates (1:ℝ) γ₀ = γ₀ := by funext j; exact one_mul _
    have he₁ : scaledRates (1:ℝ) γ₁ = γ₁ := by funext j; exact one_mul _
    rw [he₀,he₁] at hp
    exact hp
  have hB : ∀ᶠ T : ℝ in atTop, (B T).PosDef :=
    Eventually.of_forall fun T => cappedOutputModel_posDef (canonicalQubitFrame c)
      (canonicalQubitFrame_isUnit hc hc1) U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β T
  have hBh : ∀ᶠ T : ℝ in atTop, (Bh T).PosDef :=
    Eventually.of_forall fun T => cappedOutputModel_posDef (canonicalQubitFrame c)
      (canonicalQubitFrame_isUnit hc hc1) U₀ U₁ hU₀ hU₁
      (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) α β T
  have hdh := normalized_log_difference_tendsto_zero Bh Nh hBh hL hU hoh
  have hd1 := normalized_log_difference_tendsto_zero B N hB hL hU ho1
  have hmodel := cappedOutputModel_scaled_normalized_log_difference
    (canonicalQubitFrame c) (canonicalQubitFrame_isUnit hc hc1)
    U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β h hh
  change Tendsto (fun T => (-(T⁻¹)) • (CFC.log (Bh T)-CFC.log (B T)))
    atTop (𝓝 0) at hmodel
  have hsum := (hdh.add hmodel).sub hd1
  simp only [zero_add,sub_zero] at hsum
  convert hsum using 1
  funext T
  change (-(T⁻¹)) • (CFC.log (Nh T)-CFC.log (N T)) =
    (-(T⁻¹)) • (CFC.log (Nh T)-CFC.log (Bh T)) +
      (-(T⁻¹)) • (CFC.log (Bh T)-CFC.log (B T)) -
      (-(T⁻¹)) • (CFC.log (N T)-CFC.log (B T))
  simp only [smul_sub]
  abel

/-- Full Umegaki coefficient for the actual noisy output along arbitrary h_T→1.
The identical comparison self-entropy cancels exactly against fixed h=1.
Positive raw rates need not lie below a noise cap; preparations may fail to commute. -/
theorem physicalOutput_scaled_Umegaki
    {τ C₀ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hτ : τ.PosDef) (htrace : trace τ = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (h : ℝ → ℝ) (hh : Tendsto h atTop (𝓝 1)) :
    Tendsto (fun T => quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
      (physicalOutput (CFC.sqrt τ) τ U₀ U₁
        (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T) / T)
      atTop (𝓝 (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β)) := by
  have hd := physicalOutput_scaled_normalized_log_difference γ₀ γ₁ hγ₀ hγ₁
    c hc hc1 σ₀ σ₁ hα hαβ hκ hK hτ hU₀ hU₁ hcompat hnoise h hh
  have hR := comparisonOutput_tendsto τ C₀ c α β κ K hα
    (hα.trans_le hαβ) σ₀ σ₁ hnoise
  have ht := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp
    (hR.mul hd)
  have ht0 : Tendsto (fun T => (trace (comparisonOutput τ C₀ σ₀ σ₁ T *
      ((-(T⁻¹)) • (CFC.log (physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T) -
        CFC.log (physicalOutput (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ σ₀ σ₁ T))))).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, trace_zero, Complex.zero_re] using ht
  have hf := (source_physicalOutput_Umegaki γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁
    hα hαβ hκ hK hτ htrace hU₀ hU₁ hcompat hC₀ hC₁ hnoise).2
  have hsum := hf.add ht0
  simp only [add_zero] at hsum
  convert hsum using 1
  funext T
  simp only [quantumRelEntropy,matrixLog,CFC.log,C003B.PositiveTrace.rTr,
    Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,div_eq_mul_inv]
  ring

/-- The source's ONE exact-input fixed-witness path simultaneously has the
native output coefficient Y. Both inputs retain their exact helper marginal τ;
both prepared outputs are eventually faithful normalized densities. This does
not assert raw-rate padding, optimality, all-pairs equality, or DRE43 sharpness. -/
theorem source_physical_exact_input_output
    {τ C₀ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hτ : τ.PosDef) (htrace : trace τ = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (x : ℝ → ℝ)
    (hξ : 0 < rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop
      (𝓝 (rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁))) :
    ∃ h : ℝ → ℝ, Tendsto h atTop (𝓝 1) ∧
      (∀ᶠ T : ℝ in atTop,
        h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧
        FaithfulWithMarginal (comparisonState τ C₀ T) τ ∧
        FaithfulWithMarginal (physicalState (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T) τ ∧
        physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁ T (h T) = x T ∧
        (comparisonOutput τ C₀ σ₀ σ₁ T).PosDef ∧
        trace (comparisonOutput τ C₀ σ₀ σ₁ T)=1 ∧
        (physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T).PosDef ∧
        trace (physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T)=1) ∧
      Tendsto (fun T => quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
        (physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T) / T)
        atTop (𝓝 (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β)) := by
  obtain ⟨h,hh,hi⟩ := source_physical_exact_input_faithful γ₀ γ₁ hγ₀ hγ₁
    hτ htrace hU₀ hU₁ hcompat hC₀ hC₁ x hξ hx
  obtain ⟨L,hL,U,hU,horder⟩ := source_physicalOutput_scaled_capped_eventually
    c hc hc1 hα hαβ hκ hK hτ hU₀ hU₁ hcompat
  have ho := horder γ₀ γ₁ hγ₀ hγ₁ σ₀ σ₁ hnoise
  refine ⟨h,hh,?_,physicalOutput_scaled_Umegaki γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁
    hα hαβ hκ hK hτ htrace hU₀ hU₁ hcompat hC₀ hC₁ hnoise h hh⟩
  filter_upwards [hi,ho,hnoise,comparisonNoise_eventually] with T hi ho hn hη
  have hr := faithfulComparisonRegularization hτ htrace hC₀.nonneg hC₁ hη.1 hη.2
  have hcOut : (comparisonOutput τ C₀ σ₀ σ₁ T).PosDef :=
    preparedOutput_posDef hτ hr.1.posSemidef hr.2.1.posSemidef hr.2.2.1
      (mul_pos hκ (Real.exp_pos _)) (mul_pos hκ (Real.exp_pos _))
      hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hpOut : (physicalOutput (CFC.sqrt τ) τ U₀ U₁
      (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T).PosDef :=
    (((cappedOutputModel_posDef (canonicalQubitFrame c)
      (canonicalQubitFrame_isUnit hc hc1) U₀ U₁ hU₀ hU₁
      (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) α β T).smul hL
      ).isStrictlyPositive.of_le (ho (h T) hi.1).1).posDef
  refine ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hcOut,?_,hpOut,?_⟩
  · rw [comparisonOutput,preparedOutput_trace _ _ _ _ hn.2.2.1 hn.2.2.2.1,
      hr.2.2.1,htrace]
  · rw [physicalOutput,preparedOutput_trace _ _ _ _ hn.2.2.1 hn.2.2.2.1]
    simpa only [add_sub_cancel] using htrace

end C149.DRE41.ExactInputOutput
