/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FullInfiniteInputOutput
public import LeanPool.C149.C149FullInfiniteInputUpper

/-!
Epsilon witnesses and convergence for faithful physical profiles along divergent input
scales.
-/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.FullInfiniteInputEndpoint
open C149.DRE41.ExactInputCalibration C149.DRE41.InputUmegaki
open C149.DRE41.InputLog C149.DRE41.InputSandwich C149.DRE41.PhysicalWitness
open C149.DRE44.ProductPhysicalLower C149.DRE41.FixedOutputUmegaki
open C149.DRE41.NoisyOutputOrder C149.DRE44.QubitFaithfulExactLower
open C003B.QuantumEntropy C003B.PositiveTrace
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
/-- An actual faithful exact-cost physical family supplies epsilon witnesses
for either source input convention along any divergent normalized-input path. -/
theorem product_infinite_input_eventual_eps_witnesses
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    ∀ eps : ℝ,0<eps → ∀ᶠ T : ℝ in atTop,
      ∃ P ∈ C149.DRE44.FaithfulProfileDomain.faithfulAdmissiblePairs tau mode (x T),
        ((1-c^2)*beta)-eps≤C149.DRE44.PhysicalProfileSupremum.noisyOutputValue
          (sigma0 T) (sigma1 T) P/T := by
  obtain ⟨h,hh,hev⟩ := C149.FullInfiniteInputLower.exists_product_infinite_exact_scale tau
    htau ht beta (ha.trans_le hab) x hx
  have hout := C149.FullInfiniteInputLower.product_unbounded_scale_output tau htau ht c
    alpha beta hc hc1 ha hab sigma0 sigma1 hkappa hK hnoise h hh
  intro eps heps
  have hlower := (tendsto_order.mp hout).1 (((1-c^2)*beta)-eps) (sub_lt_self _ heps)
  filter_upwards [hev,hlower] with T he hl
  obtain ⟨P,hP,hPA,hPB⟩ := C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible
    tau mode _ _ he.1 he.2.1 (x T) he.2.2
  refine ⟨P,hP,?_⟩
  rw [C149.DRE44.PhysicalProfileSupremum.noisyOutputValue,hPA,hPB]
  exact hl.le

/-- Source infinity endpoint for all four exact/budget, faithful/supported
physical profiles, with an arbitrary finite faithful helper fixed before the noise limit.
The exact lower uses the new unbounded raw-scale calibration at the SAME x(T).
The upper does not assume any normalized input bound. -/
theorem physical_infinite_input_tendsto_of_cap
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hcap : C149.FullInfiniteInputUpper.RateOutputCap tau c alpha beta)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile
      (sigma0 T) (sigma1 T) tau
      mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) ∧
    Tendsto (fun T => C149.DRE44.PhysicalProfileSupremum.noisyProfile
      (sigma0 T) (sigma1 T) tau
      mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) := by
  have hb := (C149.DRE44.FaithfulProfileDomain.sourceNoise_outputValues_bddAbove
    tau htau ht c alpha beta kappa K hkappa sigma0 sigma1 hnoise mode x).mono (fun _ h => h.1)
  have hl := product_infinite_input_eventual_eps_witnesses tau htau ht c alpha beta hc hc1
    ha hab mode
    sigma0 sigma1 hkappa hK hnoise x hx
  have hu := C149.FullInfiniteInputUpper.physical_profile_saturation_limsup tau htau ht c
    alpha beta hc hc1 ha hab hcap mode
    sigma0 sigma1 hkappa hK hnoise x
  have hf :=
    C149.DRE44.FaithfulProfileDomain.faithfulProfile_tendsto_of_witnesses_and_supported_limsup
      tau mode x sigma0 sigma1 hb ((1-c^2)*beta) hl hu
  refine ⟨hf,?_⟩
  have hlo : (((1-c^2)*beta):EReal)≤Filter.liminf
      (fun T => (C149.DRE44.PhysicalProfileSupremum.noisyProfile
        (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop := by
    apply C149.DRE44.QubitPhysicalProfileLower.ereal_le_liminf_of_eventual_eps_lower
    intro eps heps
    filter_upwards [hl eps heps,hb,eventually_gt_atTop (0:ℝ)] with T hlow hbT hT
    obtain ⟨P,hP,hPL⟩ := hlow
    have hs := C149.DRE44.FaithfulProfileDomain.faithfulWitness_normalized_sandwich
      _ _ _ _ _ _ hT P hP hbT
    exact hPL.trans (hs.1.trans hs.2)
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo hu)

/-- Internal all-four-variant infinity join in the same StateDomain/InputMode
interface used for the finite-input profile theorem. -/
theorem four_variant_infinite_input_tendsto_of_cap
    (domain : C149.FaithfulAllocationComplete.StateDomain)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hcap : C149.FullInfiniteInputUpper.RateOutputCap tau c alpha beta)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.FaithfulAllocationComplete.physicalProfile domain
      (sigma0 T) (sigma1 T) tau
      mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) := by
  have hp := physical_infinite_input_tendsto_of_cap tau htau ht c alpha beta hc hc1 ha hab
    hcap mode sigma0 sigma1 hkappa hK hnoise x hx
  cases domain with
  | supported => exact hp.2
  | faithful => exact hp.1


end C149.FullInfiniteInputEndpoint
