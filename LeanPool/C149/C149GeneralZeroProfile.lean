/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralFaithfulNonempty
public import LeanPool.C149.C149GeneralPhysicalProfileUpper

/-! The zero-input-rate endpoint for all actual general-helper physical
profiles. Exact domains are genuinely populated at every finite x≥0; noise
floors make actual outputs faithful density matrices, so their ordinary
Umegaki values are nonnegative. These facts supply the lower bound before
joining the independently proved general physical limsup. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.GeneralZeroProfile
open C003B.QuantumEntropy
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.DRE44.QubitPhysicalProfileLower
open C149.DRE41.FixedOutputUmegaki C149.DRE41.NoisyOutputOrder
open C149.DRE41.PhysicalWitness
open C149.GeneralRateProfile C149.GeneralPhysicalProfileUpper
open C149.GeneralFaithfulNonempty

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- Source noise floors make both outputs actual faithful trace-one matrices.
Nonnegativity here is ordinary Umegaki nonnegativity for those matrices. -/
theorem noisyOutputValue_nonneg
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (mode : InputMode) (x : ℝ) (P : PSDPair H)
    (hP : P ∈ admissiblePairs tau mode x)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (ht0 : trace sigma0 = 1) (ht1 : trace sigma1 = 1)
    (delta0 delta1 : ℝ) (hd0 : 0 < delta0) (hd1 : 0 < delta1)
    (hf0 : delta0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0)
    (hf1 : delta1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1) :
    0≤noisyOutputValue sigma0 sigma1 P := by
  obtain ⟨hR,htR,hS,htS⟩ := admissible_noisy_outputs_faithful
    tau htau htauTrace mode x P hP sigma0 sigma1 ht0 ht1
    delta0 delta1 hd0 hd1 hf0 hf1
  exact C149.UnflaggedMixture.quantumRelEntropy_nonneg _ _ ⟨hR,htR⟩ ⟨hS,htS⟩

omit [Nonempty H] in
/-- At any finite nonnegative requested input, both physical domains contain
actual pairs. Their output-value sets are nonempty and their real suprema are
nonnegative whenever the supported output set is bounded above. -/
theorem physical_profiles_nonnegative
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (mode : InputMode) (x : ℝ) (hx : 0 ≤ x)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (ht0 : trace sigma0 = 1) (ht1 : trace sigma1 = 1)
    (delta0 delta1 : ℝ) (hd0 : 0 < delta0) (hd1 : 0 < delta1)
    (hf0 : delta0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0)
    (hf1 : delta1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1)
    (hb : BddAbove (noisyOutputValues sigma0 sigma1 tau mode x)) :
    (noisyOutputValues sigma0 sigma1 tau mode x).Nonempty ∧
      (faithfulNoisyOutputValues sigma0 sigma1 tau mode x).Nonempty ∧
      0≤noisyProfile sigma0 sigma1 tau mode x ∧
      0≤faithfulNoisyProfile sigma0 sigma1 tau mode x := by
  obtain ⟨P,hP⟩ := faithful_nonempty tau htau htauTrace mode x hx
  have hn := noisyOutputValue_nonneg tau htau htauTrace mode x P hP.1
    sigma0 sigma1 ht0 ht1 delta0 delta1 hd0 hd1 hf0 hf1
  have hval : noisyOutputValue sigma0 sigma1 P ∈
      noisyOutputValues sigma0 sigma1 tau mode x := ⟨P,hP.1,rfl⟩
  have hfval : noisyOutputValue sigma0 sigma1 P ∈
      faithfulNoisyOutputValues sigma0 sigma1 tau mode x := ⟨P,hP,rfl⟩
  exact ⟨⟨_,hval⟩,⟨_,hfval⟩,hn.trans (le_csSup hb hval),
    hn.trans (le_csSup
      (faithfulNoisyOutputValues_bddAbove_of_supported _ _ _ _ _ hb) hfval)⟩

omit [Nonempty H] in
/-- Eventual nonempty physical domains and genuine nonnegative profile
values follow from eventually nonnegative inputs and the actual source noise.
This conclusion is independent of any input-rate limit. -/
theorem sourceNoise_profiles_nonnegative
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (c alpha beta kappa K : ℝ) (hkappa : 0 < kappa)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T) (mode : InputMode) :
    ∀ᶠ T : ℝ in atTop,
      (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)).Nonempty ∧
      (faithfulNoisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)).Nonempty ∧
      0≤noisyProfile (sigma0 T) (sigma1 T) tau mode (x T) ∧
      0≤faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T) := by
  filter_upwards [hnoise,hxnonneg,
    sourceNoise_outputValues_bddAbove tau htau htauTrace
      c alpha beta kappa K hkappa sigma0 sigma1 hnoise mode x] with T hn hx hb
  exact physical_profiles_nonnegative tau htau htauTrace mode (x T) hx
    (sigma0 T) (sigma1 T) hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*alpha)) (kappa*Real.exp (-T*beta))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1 hb.1

/-- An eventually nonnegative actual real function with extended-real
limsup at most zero converges to zero. -/
lemma tendsto_zero_of_nonneg_limsup (f : ℝ → ℝ)
    (hl : ∀ᶠ T : ℝ in atTop, 0 ≤ f T)
    (hu : Filter.limsup (fun T => (f T : EReal)) atTop ≤ (0 : EReal)) :
    Tendsto f atTop (𝓝 0) := by
  have hlo : (0:EReal)≤Filter.liminf (fun T => (f T:EReal)) atTop := by
    apply ereal_le_liminf_of_eventual_eps_lower f 0
    intro eps heps
    filter_upwards [hl] with T hT
    linarith
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo hu)

/-- For an arbitrary eventually nonnegative finite requested input with
vanishing input/time ratio, both actual physical profiles converge to zero.
The mode is exact or budget, and the faithful and supported domains are the
original full coherent domains. All four endpoints therefore follow. -/
theorem physical_profiles_tendsto_zero
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 0)) (mode : InputMode) :
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
      atTop (𝓝 0) ∧
    Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
      atTop (𝓝 0) := by
  have hn := sourceNoise_profiles_nonnegative tau htau htauTrace
    c alpha beta kappa K hkappa sigma0 sigma1 hnoise x hxnonneg mode
  have hn' : ∀ᶠ T : ℝ in atTop,
      0≤noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T ∧
      0≤faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T := by
    filter_upwards [hn,eventually_gt_atTop (0:ℝ)] with T hT htime
    exact ⟨div_nonneg hT.2.2.1 htime.le,div_nonneg hT.2.2.2 htime.le⟩
  have hpzero := profile_zero tau c alpha beta htau.posSemidef hc.le hc1
    ha.le (ha.le.trans hab) hab
  have hu := physical_profile_limsup tau htau htauTrace alpha beta ha hab
    c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x 0 le_rfl hx mode
  have huf := faithful_profile_limsup tau htau htauTrace alpha beta ha hab
    c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x 0 le_rfl hx mode
  rw [hpzero] at hu huf
  exact ⟨tendsto_zero_of_nonneg_limsup _ (hn'.mono (fun _ h => h.1)) hu,
    tendsto_zero_of_nonneg_limsup _ (hn'.mono (fun _ h => h.2)) huf⟩

end C149.GeneralZeroProfile
