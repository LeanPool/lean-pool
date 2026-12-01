/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitProfileLower
public import LeanPool.C149.C149GeneralQubitCurve
public import LeanPool.C149.C149GeneralPhysicalProfileLimit

/-! The actual four physical qubit profile limits equal the printed six-branch
curve, by the independently proved matrix optimizer reduction. The same
arbitrary requested input path and noisy preparations are retained. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.GeneralQubitPhysicalCurve
open C149.GeneralQubitScalar C149.GeneralQubitProfileLower C149.GeneralRateProfile
open C149.DRE44OnePlane C149.DRE44.QubitFaithfulExactLower
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain

/-- The scalar controls alias the literal matrix optimizer without any
assumption about its value. Weak spectrum/exponent orders are retained. -/
theorem profile_eq_H (P : Params) (xi : ℝ) (hxi : 0 ≤ xi) :
    profile (tau P.p P.q) P.c P.alpha P.beta xi=P.H xi := by
  exact profile_eq_literalH P.p P.q P.c P.alpha P.beta xi
    P.hp P.hq P.hqp P.hpq P.hc P.hc1 P.ha P.hab hxi

/-- The printed six branches evaluate the actual compact matrix optimum. -/
theorem profile_eq_sixBranchValue (P : Params) (xi : ℝ) (hxi : 0 ≤ xi) :
    profile (tau P.p P.q) P.c P.alpha P.beta xi=P.sixBranchValue xi :=
  (profile_eq_H P xi hxi).trans (P.H_eq_sixBranchValue xi hxi)

/-- All four original coherent physical profiles converge to the complete
literal qubit H. Modes cover exact input and input budget; each mode retains
both full supported and faithful domains. -/
theorem four_physical_profiles_tendsto_H
    (P : Params) (hc : 0 < P.c)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise P.c P.alpha P.beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (tau P.p P.q) mode (x T)/T) atTop (𝓝 (P.H xi)) ∧
      Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T)
        (tau P.p P.q) mode (x T)/T) atTop (𝓝 (P.H xi)) := by
  have h := C149.GeneralPhysicalProfileLimit.four_physical_profiles_tendsto
    (tau P.p P.q) (tau_faithful P.p P.q P.hp P.hq P.hpq).1
    (tau_faithful P.p P.q P.hp P.hq P.hpq).2
    P.alpha P.beta P.ha P.hab P.c hc P.hc1 kappa K hkappa hK
    sigma0 sigma1 hnoise x xi hxi hxnonneg hx
  rwa [profile_eq_H P xi hxi] at h

/-- The complete printed six-branch curve is the limit of all four original
physical profiles, for general fixed controls including equal helper spectrum,
equal preparation exponents and zero input. Eventual x(T)>=0 is explicit at
the zero endpoint, as in the accepted general physical limit theorem. -/
theorem four_physical_profiles_tendsto_sixBranchValue
    (P : Params) (hc : 0 < P.c)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise P.c P.alpha P.beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (tau P.p P.q) mode (x T)/T) atTop (𝓝 (P.sixBranchValue xi)) ∧
      Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T)
        (tau P.p P.q) mode (x T)/T) atTop (𝓝 (P.sixBranchValue xi)) := by
  have h := four_physical_profiles_tendsto_H P hc kappa K hkappa hK
    sigma0 sigma1 hnoise x xi hxi hxnonneg hx
  rwa [P.H_eq_sixBranchValue xi hxi] at h

end C149.GeneralQubitPhysicalCurve
