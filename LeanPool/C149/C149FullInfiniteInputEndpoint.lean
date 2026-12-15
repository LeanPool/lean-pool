/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FullInfiniteInputEndpointInternal
public import LeanPool.C149.C149GeneralSharpSaturation

/-! The unconditional source infinite-input endpoint for arbitrary fixed finite
faithful helper spectra, general noise exponents and preparation overlap, and
all four original physical profile domains. The lower uses the SAME requested
input path, with both physical input matrices faithful. The upper covers all
coherent supported pairs and is independent of the input path. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.FullInfiniteInputEndpoint
open C149.DRE41.FixedOutputUmegaki C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- Discharge the internal cap interface by the accepted threshold saturation
proof. This is a mathematical consequence, not an additional source premise. -/
theorem sharp_rateOutputCap (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (ht : trace tau = 1) (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) :
    C149.FullInfiniteInputUpper.RateOutputCap tau c alpha beta := by
  intro F0 F1 gamma0 gamma1 _ _ hcomp C0 hC0 hCcap
  have htr : rTr tau=1 := by simp only [rTr,ht,Complex.one_re]
  exact C149.GeneralSaturation.physicalRateOutput_le_sharp_cap_trace_one tau C0 htau htr
    hC0 (sub_nonneg.mpr hCcap).posSemidef c beta hc.le hc1 (ha.le.trans hab)
    F0 F1 gamma0 gamma1 hcomp

/-- Input-independent actual supported physical profile upper, for arbitrary
real input paths. It also controls the faithful subdomain. -/
theorem physical_profile_saturation_limsup
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) :
    Filter.limsup (fun T =>
      (C149.DRE44.PhysicalProfileSupremum.noisyProfile
        (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop ≤
      ((1-c^2)*beta:EReal) := by
  exact C149.FullInfiniteInputUpper.physical_profile_saturation_limsup tau htau ht
    c alpha beta hc hc1 ha hab (sharp_rateOutputCap tau htau ht c alpha beta hc hc1 ha hab)
    mode sigma0 sigma1 hkappa hK hnoise x

/-- The genuine infinite-input limit for both physical state domains, in
either exact or budget mode, at the SAME prescribed real input path. -/
theorem physical_infinite_input_tendsto
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile
      (sigma0 T) (sigma1 T) tau mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) ∧
    Tendsto (fun T => C149.DRE44.PhysicalProfileSupremum.noisyProfile
      (sigma0 T) (sigma1 T) tau mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) := by
  exact physical_infinite_input_tendsto_of_cap tau htau ht c alpha beta hc hc1 ha hab
    (sharp_rateOutputCap tau htau ht c alpha beta hc hc1 ha hab)
    mode sigma0 sigma1 hkappa hK hnoise x hx

/-- Public all-four-variant source endpoint for every finite faithful helper
fixed before T tends to infinity, throughout 0<c<1 and 0<alpha≤beta. -/
theorem four_variant_infinite_input_tendsto
    (domain : C149.FaithfulAllocationComplete.StateDomain)
    (mode : C149.DRE44.PhysicalProfileSupremum.InputMode)
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => C149.FaithfulAllocationComplete.physicalProfile domain
      (sigma0 T) (sigma1 T) tau mode (x T)/T) atTop (𝓝 ((1-c^2)*beta)) := by
  exact four_variant_infinite_input_tendsto_of_cap domain mode tau htau ht
    c alpha beta hc hc1 ha hab (sharp_rateOutputCap tau htau ht c alpha beta hc hc1 ha hab)
    sigma0 sigma1 hkappa hK hnoise x hx

end C149.FullInfiniteInputEndpoint
