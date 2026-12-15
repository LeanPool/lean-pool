/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import LeanPool.C149.C149GeneralQubitPhysicalCurve
public import LeanPool.C149.C149CommutingPhysicalProfiles
public import LeanPool.C149.C149GeneralQubitNonconcavity
public import LeanPool.C149.Venue.Shared

/-! Checked versions of the C149 v0.6 qubit profile, physical limits, and scalar branches. -/

@[expose] public section

noncomputable section

namespace C149Pilot.Qubit

open Matrix Filter C149.GeneralQubitScalar C149.GeneralRateProfile C149.DRE44OnePlane
open C149.DRE41.FixedOutputUmegaki C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.FaithfulProfileDomain C149.CommutingPhysicalProfiles
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The literal finite-dimensional matrix optimizer equals the explicit six-branch value. -/
theorem profile_eq_sixBranchValue (P : Params) (xi : ℝ) (hxi : 0 ≤ xi) :
    profile (tau P.p P.q) P.c P.alpha P.beta xi=P.sixBranchValue xi := by
  exact C149.GeneralQubitPhysicalCurve.profile_eq_sixBranchValue P xi hxi

/-- All four original physical qubit profiles converge to the same explicit six-branch value. -/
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
  exact C149.GeneralQubitPhysicalCurve.four_physical_profiles_tendsto_sixBranchValue P hc
    kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hxnonneg hx

/-- With each of the four pinched blocks commuting with the helper, the limiting curve equals
the product benchmark. -/
theorem four_physical_profiles_tendsto_product
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) :
    ∀ (mode : InputMode) (faithful : Bool),
      Tendsto (fun T => physicalProfile (sigma0 T) (sigma1 T) tau mode (x T) faithful/T)
        atTop (𝓝 ((1-c^2)*min xi beta)) := by
  exact C149.CommutingPhysicalProfiles.four_physical_profiles_tendsto_product tau htau htauTrace
    alpha beta ha hab c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx

end C149Pilot.Qubit

namespace C149Pilot.Qubit

open C149.GeneralQubitScalar

variable (P : Params)

/-- Complete six-interval scalar formula, including coinciding branch endpoints. -/
theorem six_source_branches :
    (∀ xi∈Set.Icc 0 (P.alpha*P.d), P.H xi=P.B P.d*xi) ∧
    (∀ xi∈Set.Icc (P.alpha*P.d) (P.alpha*P.zs),
      P.H xi=P.alpha*P.w (xi/P.alpha)) ∧
    (∀ xi∈Set.Icc (P.alpha*P.zs) (P.Cap P.zs),
      P.H xi=P.a*xi+P.alpha*P.L P.zs) ∧
    (∀ xi∈Set.Icc (P.Cap P.zs) (P.Cap 1),
      P.H xi=P.a*xi+P.alpha*P.L (P.capInv xi)) ∧
    (∀ xi∈Set.Icc (P.Cap 1) P.beta,P.H xi=P.a*xi) ∧
    (∀ xi,P.beta≤xi→P.H xi=P.a*P.beta) := by
  exact C149.GeneralQubitScalar.Params.six_source_branches P

/-- Initial interval of the scalar profile. -/
theorem H_equalfloor_initial (xi : ℝ)
    (hxi : xi ∈ Set.Icc 0 (P.alpha * P.d)) : P.H xi=P.B P.d*xi := by
  exact C149.GeneralQubitScalar.Params.H_equalfloor_initial P xi hxi

/-- Rational middle branch at equal preparation exponents. -/
theorem H_equalfloor_middle (he : P.beta = P.alpha) (xi : ℝ)
    (hxi : xi ∈ Set.Icc (P.alpha * P.d) P.alpha) :
    P.H xi=P.a*xi/(P.a+P.c^2*xi/P.alpha) := by
  exact C149.GeneralQubitScalar.Params.H_equalfloor_middle P he xi hxi

/-- Saturation at equal preparation exponents. -/
theorem H_equalfloor_plateau (he : P.beta = P.alpha) (xi : ℝ) (hxi : P.alpha ≤ xi) :
    P.H xi=P.a*P.alpha := by
  exact C149.GeneralQubitScalar.Params.H_equalfloor_plateau P he xi hxi

/-- Product curve for a tracial helper. -/
theorem H_tracial (he : P.p = P.q) (xi : ℝ) : P.H xi=P.a*min xi P.beta := by
  exact C149.GeneralQubitScalar.Params.H_tracial P he xi

/-- Strict improvement over the product curve for every positive input below the final corner. -/
theorem H_strict_gain (hpq : P.q < P.p) (hc : 0 < P.c)
    (xi : ℝ) (hxi : 0 < xi) (hxis : xi < P.Cap 1) :
    P.a*min xi P.beta<P.H xi := by
  exact C149.GeneralQubitScalar.Params.H_strict_gain P hpq hc xi hxi hxis

/-- Nonconcavity on the finite unsaturated interval for a nontracial helper and unequal noise
rates. -/
theorem H_not_concaveOn (hqp : P.q < P.p) (hc : 0 < P.c)
    (hab : P.alpha < P.beta) : ¬ConcaveOn ℝ (Set.Icc 0 P.beta) P.H := by
  exact C149.GeneralQubitScalar.Params.H_not_concaveOn P hqp hc hab

end C149Pilot.Qubit

namespace C149PortBinding

section
open C149.GeneralQubitScalar
variable (P : Params)

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.capInv`. -/
theorem inverse_capacity (xi : ℝ) :
    C149.GeneralQubitScalar.Params.capInv P xi = (
    let D := (P.alpha+P.beta)*xi-(P.beta-P.alpha)^2*P.d/4;
    2*xi^2/(D+Real.sqrt (D^2-4*P.alpha*P.beta*xi^2))) := by
  rfl
end

end C149PortBinding
