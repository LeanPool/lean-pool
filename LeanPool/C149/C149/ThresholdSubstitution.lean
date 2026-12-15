/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LogWeight
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Half-line change of variables for the threshold mass integrals. -/

@[expose] public section


open MeasureTheory Set intervalIntegral
open Filter
open scoped Interval

namespace C149

/-- Half-line substitution for a monotone smooth map and a merely integrable integrand. -/
theorem integral_comp_mul_deriv_Ioi_nonneg
    {e e' g : ℝ → ℝ} {a : ℝ}
    (he : ContinuousOn e (Ici a)) (heTop : Tendsto e atTop atTop)
    (he' : ∀ x ∈ Ioi a, HasDerivAt e (e' x) x)
    (he'nonneg : ∀ x ∈ Ioi a, 0 ≤ e' x)
    (hg : IntegrableOn g (Ioi (e a)))
    (hcomp : IntegrableOn (fun x => g (e x) * e' x) (Ioi a)) :
    (∫ x in Ioi a, g (e x) * e' x) = ∫ u in Ioi (e a), g u := by
  have hfinite : ∀ b : ℝ, a < b →
      (∫ x in a..b, g (e x) * e' x) = ∫ u in e a..e b, g u := by
    intro b hb
    have hab : min a b = a := min_eq_left hb.le
    have hbb : max a b = b := max_eq_right hb.le
    have hc : ContinuousOn e [[a, b]] := by
      rw [uIcc_of_le hb.le]
      exact he.mono Icc_subset_Ici_self
    have hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt e (e' x) x := by
      intro x hx
      rw [hab, hbb] at hx
      exact he' x hx.1
    have hp : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ e' x := by
      intro x hx
      rw [hab, hbb] at hx
      exact he'nonneg x hx.1
    simpa only [Function.comp_apply, mul_comm] using
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hc hd hp (g := g))
  have hleft := intervalIntegral_tendsto_integral_Ioi a hcomp tendsto_id
  have hright := (intervalIntegral_tendsto_integral_Ioi (e a) hg heTop)
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright
    (eventuallyEq_of_mem (Ioi_mem_atTop a) hfinite)

end C149
