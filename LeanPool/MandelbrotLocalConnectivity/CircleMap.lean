/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Reflection

/-! # Lemma 3.4 of [Jas26b] for the complex derivative of the circle map

`A` is holomorphic near the unit circle and semiconjugates: `A (exp g₁) = exp g` near the axis,
inside
the strip. Then `‖A'‖ ≤ 2 exp(12π/x₀)` at every point of the unit circle, and in terms of `L`,
`log ‖A'‖ ≤ (12π + 1)(1 + L)`. What remains unformalized is the construction of `g` and `g₁` from
the
annular cover. -/

public section

open Set Filter Topology Complex Metric
open scoped Real

namespace MLC.Harnack

namespace Lift
variable {G : ℂ → ℂ} {x₀ ε T : ℝ} (H : Lift G x₀ ε T)
include H

lemma diffAt_axis (y : ℝ) : DifferentiableAt ℂ G (y * I) := by
  have := H.x₀_pos
  have := H.ε_pos
  exact H.diffAt (by simp; linarith) (by simp; linarith)

/-- On the axis the derivative is real. -/
lemma deriv_im_eq_zero (y : ℝ) : (deriv G (y * I)).im = 0 := by
  have h2 : HasDerivAt (fun z : ℂ => z * I) I (y : ℂ) := by
    simpa using (hasDerivAt_id (y : ℂ)).mul_const I
  have h3 := (HasDerivAt.comp (y : ℂ) (H.diffAt_axis y).hasDerivAt h2).real_of_complex
  have e1 : (fun x : ℝ => ((G ∘ fun z : ℂ => z * I) x).re) = fun _ => 0 := by
    ext x; exact H.re_zero _ (by simp)
  rw [e1] at h3
  have := h3.unique (hasDerivAt_const y (0 : ℝ))
  simpa using this

lemma norm_deriv_eq (y : ℝ) : ‖deriv G (y * I)‖ = (deriv G (y * I)).re := by
  have hpos : 0 < (deriv G (y * I)).re := by
    have hT := H.T_pos
    exact lt_of_lt_of_le (by positivity) (H.deriv_bounds y).1
  have e : deriv G (y * I) = ((deriv G (y * I)).re : ℂ) :=
    Complex.ext (by simp) (by simp [H.deriv_im_eq_zero y])
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by simpa using hpos.le), ofReal_re]

lemma norm_exp_axis (y : ℝ) : ‖exp (G (y * I))‖ = 1 := by
  rw [Complex.norm_exp, H.re_zero _ (by simp), Real.exp_zero]

/-- The boundary values `exp (G (iy))` fill the unit circle. -/
lemma surj_circle {w : ℂ} (hw : ‖w‖ = 1) : ∃ y : ℝ, exp (G (y * I)) = w := by
  have hT := H.T_pos
  let v : ℝ → ℝ := fun y => (G (y * I)).im
  have hv : Continuous v :=
    continuous_iff_continuousAt.2 fun y => (H.hasDerivAt_im y).continuousAt
  have hvT : v T = v 0 + 2 * π := by
    have h := H.period 0 (by simpa using H.ε_pos) (by simpa using H.x₀_pos)
    simp only [v]
    rw [zero_add] at h
    rw [h]; simp
  -- a point of the arc with the argument of `w`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v 0 ≤ arg w + n * (2 * π) ∧ arg w + n * (2 * π) ≤ v 0 + 2 * π := by
    have hp := Real.two_pi_pos
    refine ⟨⌈(v 0 - arg w) / (2 * π)⌉, ?_, ?_⟩
    · have := Int.le_ceil ((v 0 - arg w) / (2 * π))
      rw [div_le_iff₀ hp] at this; linarith
    · have := Int.ceil_lt_add_one ((v 0 - arg w) / (2 * π))
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hp] at this; linarith
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc hT.le hv.continuousOn
    (show arg w + n * (2 * π) ∈ Icc (v 0) (v T) from ⟨hn.1, by rw [hvT]; exact hn.2⟩)
  refine ⟨y, ?_⟩
  have e : G (y * I) = arg w * I + n * (2 * π * I) := by
    apply Complex.ext
    · rw [H.re_zero _ (by simp)]; simp
    · change v y = _; rw [hy]; simp
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have := norm_mul_exp_arg_mul_I w
  rwa [hw, ofReal_one, one_mul] at this

end Lift

/-- A function differentiable at `s` that vanishes just to the right of `s` has zero derivative. -/
lemma deriv_eq_zero_of_right {D : ℂ → ℂ} {s : ℂ} (hD : DifferentiableAt ℂ D s)
    (h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, D (s + t) = 0) : D s = 0 ∧ deriv D s = 0 := by
  have hline : Tendsto (fun t : ℝ => s + (t : ℂ)) (𝓝[>] 0) (𝓝 s) := by
    have : Continuous fun t : ℝ => s + (t : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : D s = 0 := tendsto_nhds_unique (hD.continuousAt.tendsto.comp hline)
    (tendsto_const_nhds.congr' (h0.mono fun t ht => ht.symm))
  refine ⟨hs, ?_⟩
  have h1 : HasDerivAt (fun z : ℂ => s + z) 1 ((0 : ℝ) : ℂ) := (hasDerivAt_id _).const_add s
  have h2 : HasDerivAt D (deriv D s) (s + ((0 : ℝ) : ℂ)) := by simpa using hD.hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => D (s + t)) (deriv D s) 0 := by
    simpa using (HasDerivAt.comp ((0 : ℝ) : ℂ) h2 h1).comp_ofReal
  refine tendsto_nhds_unique h3.tendsto_slope_zero_right (tendsto_const_nhds.congr' ?_)
  filter_upwards [h0] with t ht
  simp [ht, hs]

/-- **Lemma 3.4** for the complex derivative, on the whole unit circle. -/
theorem norm_deriv_circle_le {g g₁ A : ℂ → ℂ} {x₀ : ℝ} (H : Half g x₀ (2 * π))
    (H₁ : Half g₁ x₀ (4 * π)) (hA : ∀ w : ℂ, ‖w‖ = 1 → DifferentiableAt ℂ A w)
    (hrel : ∃ δ > 0, ∀ s : ℂ, 0 < s.re → s.re < δ → A (exp (g₁ s)) = exp (g s))
    {w : ℂ} (hw : ‖w‖ = 1) : ‖A w‖ = 1 ∧ 0 < ‖deriv A w‖ ∧
      ‖deriv A w‖ ≤ 2 * Real.exp (12 * π / x₀) := by
  obtain ⟨G, hG, hGe⟩ := H.exists_lift
  obtain ⟨G₁, hG₁, hGe₁⟩ := H₁.exists_lift
  obtain ⟨δ, hδ, hrel⟩ := hrel
  obtain ⟨y, rfl⟩ := hG₁.surj_circle hw
  set s : ℂ := y * I with hs
  have hA' := (hA _ hw).hasDerivAt
  have d1 := (hG₁.diffAt_axis y).hasDerivAt.cexp
  have d2 := (hG.diffAt_axis y).hasDerivAt.cexp
  have dc : HasDerivAt (fun z => A (exp (G₁ z)))
      (deriv A (exp (G₁ s)) * (exp (G₁ s) * deriv G₁ s)) s := HasDerivAt.comp s hA' d1
  have dD := dc.sub d2
  obtain ⟨hv, hd⟩ := deriv_eq_zero_of_right dD.differentiableAt (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t h1 h2
    have hre : (s + t).re = t := by simp [hs]
    have h1' : 0 < (s + t).re := by rw [hre]; exact h1
    have h2' : (s + t).re < δ := by rw [hre]; exact h2
    change A (exp (G₁ (s + t))) - exp (G (s + t)) = 0
    rw [hGe₁ _ h1', hGe _ h1', hrel _ h1' h2', sub_self])
  rw [dD.deriv, sub_eq_zero] at hd
  have hv' : A (exp (G₁ s)) = exp (G s) := sub_eq_zero.1 hv
  have hn := congrArg norm hd
  rw [norm_mul, norm_mul, norm_mul, hG₁.norm_exp_axis, hG.norm_exp_axis, one_mul, one_mul,
    hG.norm_deriv_eq, hG₁.norm_deriv_eq] at hn
  obtain ⟨l, u⟩ := hG.deriv_bounds y
  obtain ⟨l₁, -⟩ := hG₁.deriv_bounds y
  have hpi := Real.pi_pos
  have e1 : 2 * π / (2 * π) = 1 := by field_simp
  have e2 : 2 * π / (4 * π) = 1 / 2 := by field_simp; norm_num
  rw [e1, one_mul] at l u
  rw [e2] at l₁
  set a' := ‖deriv A (exp (G₁ s))‖
  have ha0 : 0 ≤ a' := norm_nonneg _
  have hg0 : 0 < (deriv G (y * I)).re := lt_of_lt_of_le (Real.exp_pos _) l
  refine ⟨by rw [hv']; exact hG.norm_exp_axis y, ?_, ?_⟩
  · rcases ha0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hn; linarith
    · exact h
  have h4 : a' * (1 / 2 * Real.exp (-(2 * (4 * π) / x₀))) ≤ Real.exp (2 * (2 * π) / x₀) :=
    (mul_le_mul_of_nonneg_left l₁ ha0).trans (hn.le.trans u)
  have h5 : Real.exp (12 * π / x₀) = Real.exp (2 * (2 * π) / x₀) * Real.exp (2 * (4 * π) / x₀) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : Real.exp (-(2 * (4 * π) / x₀)) * Real.exp (2 * (4 * π) / x₀) = 1 := by
    rw [← Real.exp_add]; simp
  rw [h5]
  calc a' = 2 * (a' * (1 / 2 * Real.exp (-(2 * (4 * π) / x₀)))) * Real.exp (2 * (4 * π) / x₀) := by
        linear_combination (-a') * h6
    _ ≤ 2 * Real.exp (2 * (2 * π) / x₀) * Real.exp (2 * (4 * π) / x₀) := by gcongr
    _ = _ := by ring

/--
**Lemma 3.4** in terms of `L`, with `x₀ = min 1 (h/2)` and `h = 2π²/L`. For `L = 0` take `x₀ = 1`.
-/
theorem lemma_3_4 {g g₁ A : ℂ → ℂ} {L x₀ : ℝ} (hL : 0 ≤ L)
    (hx₀ : x₀ = if L = 0 then 1 else min 1 (π ^ 2 / L)) (H : Half g x₀ (2 * π))
    (H₁ : Half g₁ x₀ (4 * π)) (hA : ∀ w : ℂ, ‖w‖ = 1 → DifferentiableAt ℂ A w)
    (hrel : ∃ δ > 0, ∀ s : ℂ, 0 < s.re → s.re < δ → A (exp (g₁ s)) = exp (g s)) {w : ℂ}
    (hw : ‖w‖ = 1) : Real.log ‖deriv A w‖ ≤ (12 * π + 1) * (1 + L) :=
  by
  obtain ⟨-, h0, h1⟩ := norm_deriv_circle_le H H₁ hA hrel hw
  refine log_deriv_le hL ?_ h0 h1
  have hpi := Real.pi_pos
  rw [hx₀]
  split_ifs with h
  · simp [h]
  · have hL' : 0 < L := lt_of_le_of_ne hL (Ne.symm h)
    have h3 : 0 < L / π ^ 2 := by positivity
    rcases min_choice 1 (π ^ 2 / L) with h2 | h2 <;> rw [h2]
    · simp only [ne_eq, one_ne_zero, not_false_eq_true, div_self, le_add_iff_nonneg_right,
        ge_iff_le]
      positivity
    · rw [one_div_div]; linarith

/-! ### Sanity check: the hypotheses hold for `A w = w²`, `g s = s`, `g₁ s = s / 2` -/

end MLC.Harnack
