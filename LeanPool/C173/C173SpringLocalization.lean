/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

/-! # Localization of the reduced spring parameter

Appendix F's mean-value argument for arbitrary competing parameters in the
fixed interval. The scalar function is the fixed probe of the reduced
root-density map. Its uniform derivative bound is a hypothesis here.
-/

@[expose] public section

namespace C173.SpringProfile

open Set

/-- The F7 absolute secant bound follows from a derivative lower bound on the
whole interval, including when the competitor lies below the baseline. -/
theorem probe_secant {a b c g k₀ k : ℝ} {probe : ℝ → ℝ}
    (hs : ContinuousOn probe (Icc a b))
    (hd : DifferentiableOn ℝ probe (Ioo a b))
    (hslope : ∀ x ∈ Ioo a b, c * g ^ 2 ≤ deriv probe x)
    (hk₀ : k₀ ∈ Icc a b) (hk : k ∈ Icc a b) :
    c * g ^ 2 * |k - k₀| ≤ |probe k - probe k₀| := by
  have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hs
    (by simpa only [interior_Icc] using hd) (by simpa only [interior_Icc] using hslope)
  rcases le_total k₀ k with hkk | hkk
  · rw [abs_of_nonneg (sub_nonneg.mpr hkk)]
    exact (h k₀ hk₀ k hk hkk).trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hkk), neg_sub]
    apply (h k hk k₀ hk₀ hkk).trans
    simpa only [neg_sub] using neg_le_abs (probe k - probe k₀)

/-- A competing fourth-order error forces second-order spring localization.
The competitor may be chosen separately for every positive `g`. -/
theorem localized_spring_displacement {a b c g k₀ k M : ℝ} {probe : ℝ → ℝ}
    (hc : 0 < c) (hg : 0 < g) (hs : ContinuousOn probe (Icc a b))
    (hd : DifferentiableOn ℝ probe (Ioo a b))
    (hslope : ∀ x ∈ Ioo a b, c * g ^ 2 ≤ deriv probe x)
    (hk₀ : k₀ ∈ Icc a b) (hk : k ∈ Icc a b)
    (hmatch : |probe k - probe k₀| ≤ M * g ^ 4) :
    |k - k₀| ≤ (M / c) * g ^ 2 := by
  have h := (probe_secant hs hd hslope hk₀ hk).trans hmatch
  have hg2 : 0 < g ^ 2 := by positivity
  rw [show M / c * g ^ 2 = M * g ^ 4 / (c * g ^ 2) by
    field_simp [hc.ne', hg.ne']]
  exact (le_div_iff₀ (mul_pos hc hg2)).2 (by linarith)

end C173.SpringProfile
