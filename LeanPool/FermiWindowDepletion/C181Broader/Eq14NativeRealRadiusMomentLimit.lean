/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeRealRadiusProfileMoments
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Eq14 Native Real Radius Moment Limit -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Pointwise Topology

namespace C181Broader

private theorem eq14_tendsto_of_real_radius_error (f g : ℝ → ℝ) (K J : ℝ)
    (hf : Tendsto f atTop (𝓝 J))
    (hErr : ∀ᶠ R : ℝ in atTop, |f R - g R| ≤ K / R) :
    Tendsto g atTop (𝓝 J) := by
  have hK : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hA : Tendsto (fun R : ℝ => |f R-g R|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun R => abs_nonneg (f R-g R))) hErr hK
  have hD : Tendsto (fun R : ℝ => f R-g R) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using hA)
  simpa only [sub_zero, sub_sub_cancel] using hf.sub hD

/-- Transfer the accepted actual real-R hard-angular limit of one
fixed Cartesian power to the finite profile moment under the proved
Eq. (47) error. The hard action here is the real original angular series
of the same convex bodies/dilation, not a synthetic pressure. -/
theorem eq14_tendsto_actual_power_profile_moment {d : ℕ} (A F : Set (PhysicalSpace d))
    (n : ℕ) (C ν J : ℝ) (h : ℝ → ℝ → ℝ)
    (hHard : Tendsto (fun R : ℝ =>
      -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
        R^(eq14NativePowerDim d n + 1)) atTop (𝓝 J))
    (hErr : ∀ R : ℝ, 1 ≤ R →
      |(-Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0)) /
          R^((n + 1) * d + 1) - ∫ t in Ioc (0 : ℝ) C, (h R t)^(n + 1)| ≤
        ((2 * ν)^(n + 1) * Real.log (n + 1) + 2 * ν^(n + 1)) / R) :
    Tendsto (fun R : ℝ => ∫ t in Ioc (0 : ℝ) C, (h R t)^(n + 1)) atTop (𝓝 J) := by
  have hSame : Tendsto (fun R : ℝ =>
      -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
        R^((n + 1) * d + 1)) atTop (𝓝 J) :=
    hHard.congr' (Eventually.of_forall fun R =>
      congrArg (fun k : ℕ =>
        -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
          R^(k + 1)) (eq14_native_power_dimension d n))
  exact eq14_tendsto_of_real_radius_error _ _ _ _ hSame ((eventually_ge_atTop (1 : ℝ)).mono hErr)

end C181Broader
