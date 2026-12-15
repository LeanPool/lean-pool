/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Herbst integration step (helper for `herbst_concentration`)

If `H` is differentiable with `H 0 = 0` and `s H'(s) - H(s) ≤ κ s²` on `(0, λ)`, then
`H(λ) ≤ λ H'(0) + κ λ²`.  This is the integration of `(H(s)/s)' ≤ κ` from `0`, carried out with
`dslope`, which extends `H(s)/s` continuously to `s = 0` with value `H'(0)`.  The negative-side
version is obtained by composing with `s ↦ -s`.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.Strict.Improvement.HerbstAux

/-- Integration of `(H(s)/s)' ≤ κ` over `(0, λ)`. -/
theorem herbst_ode_pos {H : ℝ → ℝ} (hH : Differentiable ℝ H) (h0 : H 0 = 0) {κ l : ℝ}
    (hl : 0 < l) (h : ∀ s ∈ Ioo 0 l, s * deriv H s - H s ≤ κ * s ^ 2) :
    H l ≤ l * deriv H 0 + κ * l ^ 2 := by
  have hcont : Continuous (dslope H 0) :=
    continuousOn_univ.1
      ((continuousOn_dslope Filter.univ_mem).2 ⟨hH.continuous.continuousOn, hH 0⟩)
  have hanti : AntitoneOn (fun s => dslope H 0 s - κ * s) (Icc 0 l) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 l)
    · exact (hcont.sub (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Icc]
      intro s hs
      have hd : DifferentiableAt ℝ (dslope H 0) s :=
        (differentiableAt_dslope_of_ne hs.1.ne').2 (hH s)
      exact (hd.sub (differentiableAt_id.const_mul κ)).differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs0 : s ≠ 0 := hs.1.ne'
      have hev : dslope H 0 =ᶠ[nhds s] fun x => x⁻¹ * H x := by
        filter_upwards [isOpen_ne.mem_nhds hs0] with x hx
        rw [dslope_of_ne _ hx, slope_def_field]
        simp [h0, div_eq_inv_mul]
      have hd : HasDerivAt (fun x => x⁻¹ * H x) (-(s ^ 2)⁻¹ * H s + s⁻¹ * deriv H s) s := by
        have := (hasDerivAt_inv hs0).mul (hH s).hasDerivAt
        convert this using 1
      have hd' : HasDerivAt (fun s => dslope H 0 s - κ * s)
          (-(s ^ 2)⁻¹ * H s + s⁻¹ * deriv H s - κ) s := by
        have := (hd.congr_of_eventuallyEq hev).sub ((hasDerivAt_id s).const_mul κ)
        convert this using 1
        · funext x; simp
        · simp
      rw [hd'.deriv]
      have hs2 : 0 < s ^ 2 := by positivity
      have key := h s hs
      have : -(s ^ 2)⁻¹ * H s + s⁻¹ * deriv H s = (s * deriv H s - H s) / s ^ 2 := by
        field_simp
        ring
      rw [this]
      have : (s * deriv H s - H s) / s ^ 2 ≤ κ := by
        rw [div_le_iff₀ hs2]; exact key
      linarith
  have h1 := hanti ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩ hl.le
  simp only [dslope_same, mul_zero, sub_zero] at h1
  rw [dslope_of_ne _ hl.ne', slope_def_field] at h1
  simp only [h0, sub_zero] at h1
  have h2 : H l / l ≤ deriv H 0 + κ * l := by linarith
  rw [div_le_iff₀ hl] at h2
  nlinarith

/-- Integration of `(H(s)/s)' ≤ κ` over `(-λ, 0)`, giving `H(-λ) ≤ -λ H'(0) + κ λ²`. -/
theorem herbst_ode_neg {H : ℝ → ℝ} (hH : Differentiable ℝ H) (h0 : H 0 = 0) {κ l : ℝ}
    (hl : 0 < l) (h : ∀ s ∈ Ioo (-l) 0, s * deriv H s - H s ≤ κ * s ^ 2) :
    H (-l) ≤ -l * deriv H 0 + κ * l ^ 2 := by
  have hH' : Differentiable ℝ (fun s => H (-s)) := hH.comp differentiable_neg
  have key := herbst_ode_pos (H := fun s => H (-s)) hH' (by simpa using h0) hl (κ := κ) (by
    intro s hs
    have := h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [deriv_comp_neg]
    nlinarith)
  rw [deriv_comp_neg] at key
  simp only [neg_zero] at key
  linarith

end AhlbergHoffman.Strict.Improvement.HerbstAux
