/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralPhysicalProfileLimit
public import LeanPool.C149.C149GeneralPhysicalLocalUniform
public import LeanPool.C149.C149FullInfiniteInputEndpoint
public import LeanPool.C149.C149GeneralProfileAttainment
public import LeanPool.C149.C149GeneralProfileRegularity
public import LeanPool.C149.C149LabelDiagonalAttainers
public import LeanPool.C149.C149GeneralRateProfile
public import LeanPool.C149.C149GeneralRawPadding
public import LeanPool.C149.C149GeneralSharpSaturation
public import LeanPool.C149.Venue.Shared

/-! The prescribed-spectrum profile limit, attainment, regularity and model bindings. -/

@[expose] public section
noncomputable section

namespace C149.GeneralPhysicalProfileLimit
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C149Pilot.Noise
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.GeneralRateProfile
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem four_physical_profiles_tendsto_palomar
    (τ : Matrix H H ℂ) (hτ : τ.PosDef) (htrace : trace τ = 1)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T / T) atTop (𝓝 ξ)) :
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T)
        atTop (𝓝 (profile τ c α β ξ)) ∧
      Tendsto (fun T => faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T)
        atTop (𝓝 (profile τ c α β ξ)) := by
  exact C149.GeneralPhysicalProfileLimit.four_physical_profiles_tendsto
    τ hτ htrace α β hα hαβ c hc hc1 κ K hκ hK σ₀ σ₁ hnoise x ξ hξ hxnonneg hx

end C149.GeneralPhysicalProfileLimit

namespace C149.GeneralPhysicalLocalUniform
open Matrix Filter Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C149Pilot.Noise
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.GeneralRateProfile C149.GeneralPhysicalProfileLimit
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem four_physical_profiles_locallyUniformlyOn_palomar
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1) :
    ∀ mode : InputMode,
      TendstoLocallyUniformlyOn
        (fun T z => noisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop (Ici 0) ∧
      TendstoLocallyUniformlyOn
        (fun T z => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop (Ici 0) := by
  exact C149.GeneralPhysicalLocalUniform.four_physical_profiles_locallyUniformlyOn
    tau htau htrace alpha beta ha hab c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise

end C149.GeneralPhysicalLocalUniform

namespace C149.FullInfiniteInputEndpoint
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C149Pilot.Noise C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem physical_infinite_input_tendsto_palomar
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T / T) atTop atTop) :
    Tendsto (fun T => C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile
      (sigma0 T) (sigma1 T) tau mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) ∧
    Tendsto (fun T => C149.DRE44.PhysicalProfileSupremum.noisyProfile
      (sigma0 T) (sigma1 T) tau mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) := by
  exact C149.FullInfiniteInputEndpoint.physical_infinite_input_tendsto
    tau htau ht c alpha beta hc hc1 ha hab mode sigma0 sigma1 hkappa hK hnoise x hx

end C149.FullInfiniteInputEndpoint

namespace C149.LabelDiagonalAttainers
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open C003B.QuantumEntropy C149.PhysicalHS
open C149Pilot.Noise
open C149.DRE41.NoisyOutputOrder
open C149.GeneralRateProfile
open C149.CommutingProductWitness
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

theorem exists_labelDiagonal_exact_profile_path_palomar
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 < xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) :
    ∃ R S : ℝ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ,
      (∀ T, LabelDiagonal (R T) ∧ LabelDiagonal (S T)) ∧
      (∀ᶠ T : ℝ in atTop,
        (R T).PosDef ∧ (S T).PosDef ∧
        C003B.TracialBinaryCQ.helperMarginal (R T)=tau ∧
        C003B.TracialBinaryCQ.helperMarginal (S T)=tau ∧
        quantumRelEntropy (R T) (S T)=x T) ∧
      Tendsto (fun T => quantumRelEntropy
        (preparedOutput (sigma0 T) (sigma1 T)
          (physicalLabelBlock (R T) 0) (physicalLabelBlock (R T) 1))
        (preparedOutput (sigma0 T) (sigma1 T)
          (physicalLabelBlock (S T) 0) (physicalLabelBlock (S T) 1))/T)
        atTop (𝓝 (profile tau c alpha beta xi)) := by
  exact C149.LabelDiagonalAttainers.exists_labelDiagonal_exact_profile_path
    tau htau htauTrace alpha beta ha hab c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx

end C149.LabelDiagonalAttainers
