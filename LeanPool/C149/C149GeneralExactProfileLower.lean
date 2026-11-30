/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralWitnessProfileLower
public import LeanPool.C149.C149GeneralPhysicalProfileUpper
public import LeanPool.C149.C149GeneralExactRawWitness

/-! The exact native general-helper witness supplies the literal finite-rate
profile lower coefficient. The automatic maximizing-witness construction is
joined below; the helper keeps the same requested path, noise and physical
witness for the faithful and supported domains. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.GeneralExactProfileLower
open C149.DRE41.ExactInputCalibration C149.DRE41.ExactInputOutput
open C149.DRE41.PhysicalWitness C149.DRE41.FixedOutputUmegaki
open C149.DRE41.InputUmegaki C003B.QuantumEntropy
open C149.DRE41.GeneralWitnessProfileLower
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.DRE44.QubitPhysicalProfileLower
open C149.GeneralRateProfile C149.GeneralPhysicalProfileUpper C149.GeneralRawPadding

variable {H J₀ J₁ : Type*}
  [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

omit [Nonempty H] in
/-- Both lower bounds are obtained from the particular actual path h(T)
that is also exposed in the public existence theorem, using the same physical
comparison/reference pair before taking either physical supremum. -/
private theorem exact_profile_path_liminf
    {τ C₀ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (c : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K ξ : ℝ}
    (hκ : 0 < κ) (hτ : τ.PosDef) (htrace : trace τ = 1)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (x h : ℝ → ℝ)
    (hev : ∀ᶠ T : ℝ in atTop,
      h T ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      FaithfulWithMarginal (comparisonState τ C₀ T) τ ∧
      FaithfulWithMarginal (physicalState (CFC.sqrt τ) τ U₀ U₁
        (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T) τ ∧
      quantumRelEntropy (comparisonState τ C₀ T)
        (physicalState (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T) = x T)
    (hlim : Tendsto (fun T => quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
      (physicalOutput (CFC.sqrt τ) τ U₀ U₁
        (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T) / T)
      atTop (𝓝 (profile τ c α β ξ))) (mode : InputMode) :
    (profile τ c α β ξ:EReal) ≤ Filter.liminf
      (fun T => (faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop ∧
    (profile τ c α β ξ:EReal) ≤ Filter.liminf
      (fun T => (noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop := by
  have hb := sourceNoise_outputValues_bddAbove τ hτ htrace c α β κ K hκ
    σ₀ σ₁ hnoise mode x
  have heps (eps : ℝ) (heps : 0 < eps) : ∀ᶠ T : ℝ in atTop,
      profile τ c α β ξ-eps ≤ faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T ∧
      profile τ c α β ξ-eps ≤ noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T := by
    have hl := (tendsto_order.mp hlim).1
      (profile τ c α β ξ-eps) (sub_lt_self _ heps)
    filter_upwards [hev,hb,hl,eventually_gt_atTop (0:ℝ)] with T hT hbT hlT htime
    obtain ⟨P,hP,hPA,hPB⟩ := C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible
      τ mode _ _ hT.2.1 hT.2.2.1 (x T) hT.2.2.2
    have hvalue : noisyOutputValue (σ₀ T) (σ₁ T) P =
        quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
          (physicalOutput (CFC.sqrt τ) τ U₀ U₁
            (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T) := by
      rw [noisyOutputValue,hPA,hPB]
      rfl
    obtain ⟨hfaith,hsub⟩ := faithfulWitness_normalized_sandwich
      (σ₀ T) (σ₁ T) τ mode (x T) T htime P hP hbT.1
    rw [hvalue] at hfaith
    have hlow := hlT.le.trans hfaith
    exact ⟨hlow,hlow.trans hsub⟩
  constructor
  · apply ereal_le_liminf_of_eventual_eps_lower
    intro eps hepspos
    exact (heps eps hepspos).mono (fun _ hT => hT.1)
  · apply ereal_le_liminf_of_eventual_eps_lower
    intro eps hepspos
    exact (heps eps hepspos).mono (fun _ hT => hT.2)

/-- The actual source path, with its exact ordinary input divergence and
literal maximizing output coefficient. This uses one h(T), one comparison,
one physical reference, the given preparations and the given x(T). -/
private theorem raw_witness_exact_profile_path
    {τ C₀ : Matrix H H ℂ} {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K ξ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hτ : τ.PosDef) (htrace : trace τ = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (hξ : 0 < ξ) (hinput : rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁ = ξ)
    (houtput : nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β = profile τ c α β ξ)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    ∃ h : ℝ → ℝ, Tendsto h atTop (𝓝 1) ∧
      (∀ᶠ T : ℝ in atTop,
        h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧
        FaithfulWithMarginal (comparisonState τ C₀ T) τ ∧
        FaithfulWithMarginal (physicalState (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T) τ ∧
        quantumRelEntropy (comparisonState τ C₀ T)
          (physicalState (CFC.sqrt τ) τ U₀ U₁
            (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T)=x T) ∧
      Tendsto (fun T => quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
        (physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T)/T)
        atTop (𝓝 (profile τ c α β ξ)) := by
  have hraw : 0 < rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁ := by rwa [hinput]
  have hxraw : Tendsto (fun T : ℝ => x T/T) atTop
      (𝓝 (rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁)) := by rwa [hinput]
  obtain ⟨h,hh,hev,hlim⟩ := source_physical_exact_input_output
    γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁ hα hαβ hκ hK hτ htrace
    hU₀ hU₁ hcompat hC₀ hC₁ hnoise x hraw hxraw
  refine ⟨h,hh,?_,?_⟩
  · filter_upwards [hev] with T hT
    exact ⟨hT.1,hT.2.1,hT.2.2.1,hT.2.2.2.1⟩
  · simpa only [houtput] using hlim

/-- At every positive finite input rate, one actual physical path realizes
exactly the requested input and the attained literal general-helper profile.
The capped optimizer and raw padding are constructed internally. The same raw
witness supplies both physical profile liminfs for every input mode. No
realizability, optimizer or padding premise is imposed on this theorem. -/
theorem positive_profile_path_and_liminf
    (τ : Matrix H H ℂ) (hτ : τ.PosDef) (htrace : trace τ = 1)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 < ξ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    ∃ (S₀ S₁ : Finset H) (C₀ : Matrix H H ℂ)
      (U₀ : Matrix H S₀ ℂ) (U₁ : Matrix H S₁ ℂ)
      (γ₀ : S₀ → ℝ) (γ₁ : S₁ → ℝ) (h : ℝ → ℝ),
      (C₀.PosSemidef ∧ C₀ ≤ τ ∧ U₀ᴴ*U₀=1 ∧ U₁ᴴ*U₁=1 ∧ U₀ᴴ*τ*U₁=0 ∧
        (∀ j, 0 < γ₀ j) ∧ (∀ j, 0 < γ₁ j) ∧
        rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁=ξ ∧
        nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β=profile τ c α β ξ) ∧
      (Tendsto h atTop (𝓝 1) ∧
        (∀ᶠ T : ℝ in atTop,
          h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧
          FaithfulWithMarginal (comparisonState τ C₀ T) τ ∧
          FaithfulWithMarginal (physicalState (CFC.sqrt τ) τ U₀ U₁
            (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T) τ ∧
          quantumRelEntropy (comparisonState τ C₀ T)
            (physicalState (CFC.sqrt τ) τ U₀ U₁
              (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T)=x T) ∧
        Tendsto (fun T => quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
          (physicalOutput (CFC.sqrt τ) τ U₀ U₁
            (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T)/T)
          atTop (𝓝 (profile τ c α β ξ))) ∧
      (∀ mode : InputMode,
        (profile τ c α β ξ:EReal) ≤ Filter.liminf
          (fun T => (faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop ∧
        (profile τ c α β ξ:EReal) ≤ Filter.liminf
          (fun T => (noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop) := by
  obtain ⟨S₀,S₁,C₀,U₀,U₁,γ₀,γ₁,hC₀,hC₁,hU₀,hU₁,hcompat,hγ₀,hγ₁,hinput,houtput⟩ :=
    exists_exact_raw_profile_witness τ hτ htrace c α β ξ hc hc1 hα hαβ hξ
  have hC₁le : C₀ ≤ τ := sub_nonneg.mp hC₁.nonneg
  obtain ⟨h,hh,hev,hlim⟩ := raw_witness_exact_profile_path
    γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁ hα hαβ hκ hK hτ htrace
    hU₀ hU₁ hcompat hC₀ hC₁le hnoise hξ hinput houtput x hx
  refine ⟨S₀,S₁,C₀,U₀,U₁,γ₀,γ₁,h,
    ⟨hC₀,hC₁le,hU₀,hU₁,hcompat,hγ₀,hγ₁,hinput,houtput⟩,⟨hh,hev,hlim⟩,?_⟩
  intro mode
  exact exact_profile_path_liminf γ₀ γ₁ c σ₀ σ₁ hκ hτ htrace hnoise
    x h hev hlim mode

/-- The literal attained rate profile is a lower bound for both physical
profile liminfs at every positive input rate and either exact/budget mode. -/
theorem positive_physical_profiles_liminf
    (τ : Matrix H H ℂ) (hτ : τ.PosDef) (htrace : trace τ = 1)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 < ξ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) (mode : InputMode) :
    (profile τ c α β ξ:EReal) ≤ Filter.liminf
      (fun T => (faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop ∧
    (profile τ c α β ξ:EReal) ≤ Filter.liminf
      (fun T => (noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hlower⟩ := positive_profile_path_and_liminf
    τ hτ htrace α β hα hαβ c hc hc1 κ K hκ hK σ₀ σ₁ hnoise x ξ hξ hx
  exact hlower mode



end C149.GeneralExactProfileLower
