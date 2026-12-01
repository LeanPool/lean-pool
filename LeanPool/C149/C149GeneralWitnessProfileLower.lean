/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41ExactInputOutput
public import LeanPool.C149.C149FaithfulProfileDomain

/-! C149/C003-B: the native general finite-spectrum physical witness gives
an actual profile lower bound. Sources: DRE41 sections 2.4--2.5 and the
fixed-spectrum manuscript's exact-input converse. This joins the accepted
same-path exact-input/output theorem to the existing full coherent supported
and faithful physical profiles by their literal coordinate equivalence.

The raw rates are arbitrary positive rates on arbitrary compatible partial
frames; no rate cap is imposed on them. The requested path has positive raw
input coefficient. The conclusion is the existing nativeY lower coefficient,
for exact and budget domains, rather than H_tau equality or optimization over
all compatible capped tuples. No raw-rate padding or zero-input endpoint is
proved here. The helper, comparison, reference and noisy outputs are unchanged.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.GeneralWitnessProfileLower
open C149.DRE41.ExactInputCalibration C149.DRE41.ExactInputOutput
open C149.DRE41.PhysicalWitness C149.DRE41.InputUmegaki
open C149.DRE41.FixedOutputUmegaki C149.DRE41.NoisyOutputOrder
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.FaithfulProfileDomain
open C003B.QuantumEntropy

variable {H J₀ J₁ : Type*}
  [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

/-- The same faithful exact-input native witness supplies a genuine eventual
epsilon lower bound for both actual full coherent profile domains. The
existence and finite upper bounds of both output sets are also derived here,
rather than assumed as asymptotic profile hypotheses. `mode` is arbitrary,
so this includes both exact and budget input constraints. -/
theorem general_witness_physical_profile_lower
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
      (𝓝 (rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁)))
    (mode : InputMode) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      (faithfulNoisyOutputValues (σ₀ T) (σ₁ T) τ mode (x T)).Nonempty ∧
      (noisyOutputValues (σ₀ T) (σ₁ T) τ mode (x T)).Nonempty ∧
      BddAbove (faithfulNoisyOutputValues (σ₀ T) (σ₁ T) τ mode (x T)) ∧
      BddAbove (noisyOutputValues (σ₀ T) (σ₁ T) τ mode (x T)) ∧
      nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β-eps ≤
        faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T ∧
      nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β-eps ≤
        noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T := by
  obtain ⟨h,hh,hev,houtlim⟩ := source_physical_exact_input_output
    γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁ hα hαβ hκ hK hτ htrace
    hU₀ hU₁ hcompat hC₀ hC₁ hnoise x hξ hx
  have hbounded := sourceNoise_outputValues_bddAbove τ hτ htrace
    c α β κ K hκ σ₀ σ₁ hnoise mode x
  intro eps heps
  have hlower := (tendsto_order.mp houtlim).1
    (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β-eps) (sub_lt_self _ heps)
  filter_upwards [hev,hbounded,hlower,eventually_gt_atTop (0:ℝ)]
    with T hevT hbT hlT hT
  obtain ⟨P,hP,hPA,hPB⟩ :=
    C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible τ mode _ _
      hevT.2.1 hevT.2.2.1 (x T) hevT.2.2.2.1
  have hvalue : noisyOutputValue (σ₀ T) (σ₁ T) P =
      quantumRelEntropy (comparisonOutput τ C₀ σ₀ σ₁ T)
        (physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) σ₀ σ₁ T) := by
    rw [noisyOutputValue,hPA,hPB]
    rfl
  have hfaithful : noisyOutputValue (σ₀ T) (σ₁ T) P ∈
      faithfulNoisyOutputValues (σ₀ T) (σ₁ T) τ mode (x T) := ⟨P,hP,rfl⟩
  have hsupported : noisyOutputValue (σ₀ T) (σ₁ T) P ∈
      noisyOutputValues (σ₀ T) (σ₁ T) τ mode (x T) := ⟨P,hP.1,rfl⟩
  obtain ⟨hfaith,hsubset⟩ := faithfulWitness_normalized_sandwich
    (σ₀ T) (σ₁ T) τ mode (x T) T hT P hP hbT.1
  have hlow : nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β-eps ≤
      faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T := by
    rw [hvalue] at hfaith
    exact hlT.le.trans hfaith
  exact ⟨⟨_,hfaithful⟩,⟨_,hsupported⟩,hbT.2,hbT.1,hlow,hlow.trans hsubset⟩

/-- Extended-real liminf lower bounds for the existing nativeY, simultaneously
for faithful and supported physical profiles and either input mode. No
boundedness of the normalized profile, exact optimizer, or limiting profile
equality is assumed. -/
theorem general_witness_physical_profile_liminf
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
      (𝓝 (rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁)))
    (mode : InputMode) :
    (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β:EReal) ≤ Filter.liminf
      (fun T => (faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop ∧
    (nativeY τ C₀ c U₀ U₁ γ₀ γ₁ α β:EReal) ≤ Filter.liminf
      (fun T => (noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T:EReal)) atTop := by
  have hlower := general_witness_physical_profile_lower
    γ₀ γ₁ hγ₀ hγ₁ c hc hc1 σ₀ σ₁ hα hαβ hκ hK hτ htrace
    hU₀ hU₁ hcompat hC₀ hC₁ hnoise x hξ hx mode
  constructor
  · apply ereal_le_liminf_of_eventual_eps_lower
    intro eps heps
    filter_upwards [hlower eps heps] with T hT
    exact hT.2.2.2.2.1
  · apply ereal_le_liminf_of_eventual_eps_lower
    intro eps heps
    filter_upwards [hlower eps heps] with T hT
    exact hT.2.2.2.2.2

end C149.DRE41.GeneralWitnessProfileLower
