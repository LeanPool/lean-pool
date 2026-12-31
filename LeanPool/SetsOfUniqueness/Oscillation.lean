/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Cutoff
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Oscillation in the Wiener algebra (PROOF.md, 2.7)

For `v` in the Wiener algebra the modulus `osc v ρ` tends to `0` with `ρ`, and it bounds the change
of `v` over distances at most `ρ`. The main result, `exists_near`, is the same in norm: near a point
`x₀` the function `v` is the constant `v(x₀)` up to an error of norm at most `C osc v ρ`. It is used
for local inverses (6.3) and for the key estimate (7.1).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The modulus `∑ |v̂(n)| min(1, |n| ρ)` of (2.7). -/
noncomputable def osc (v : Wiener) (ρ : ℝ) : ℝ :=
  ∑' n : ℤ, ‖coeff v n‖ * min 1 (|(n : ℝ)| * ρ)

/-- The series that defines `osc v ρ` converges for `ρ ≥ 0`. -/
theorem osc_summable (v : Wiener) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable fun n : ℤ => ‖coeff v n‖ * min 1 (|(n : ℝ)| * ρ) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (by positivity))
    (fun n => mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)) (summable_norm_coeff v)

/-- (2.7) The modulus `osc v ρ` tends to `0` as `ρ` decreases to `0`. -/
theorem tendsto_osc (v : Wiener) : Tendsto (osc v) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun (ρ : ℝ) (n : ℤ) => ‖coeff v n‖ * min 1 (|(n : ℝ)| * ρ)) (g := fun _ => 0)
    (summable_norm_coeff v) (fun n => ?_) ?_
  · rw [tsum_zero] at h; exact h
  · have : Continuous fun ρ : ℝ => ‖coeff v n‖ * min 1 (|(n : ℝ)| * ρ) := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero, min_eq_right zero_le_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ n
    have hρ' : (0 : ℝ) < ρ := hρ
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)

/-- The character `x ↦ exp (i n x)` is Lipschitz with constant `|n|`. -/
theorem norm_fourier_sub_le (n : ℤ) (x y : ℝ) :
    ‖(AddCircle.fourier n (x : 𝕋) : ℂ) - AddCircle.fourier n (y : 𝕋)‖ ≤ |(n : ℝ)| * |x - y| := by
  have e : ∀ x : ℝ, (AddCircle.fourier n (x : 𝕋) : ℂ) =
      Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  rw [e, e]
  have : Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) - Complex.exp (((n * y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((n * y : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((n * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Characters have absolute value `1`. -/
theorem norm_fourier_eq (n : ℤ) (x : 𝕋) : ‖(AddCircle.fourier n x : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_apply]; exact Circle.norm_coe _

/-- (2.7) If `|x - y| ≤ ρ`, then `|v(x) - v(y)| ≤ 2 osc v ρ`. -/
theorem norm_ev_sub_le (v : Wiener) (x y ρ : ℝ) (h : |x - y| ≤ ρ) :
    ‖ev v (x : 𝕋) - ev v (y : 𝕋)‖ ≤ 2 * osc v ρ := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans h
  have h1 := (hasSum_ev v (x : 𝕋)).sub (hasSum_ev v (y : 𝕋))
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded ((osc_summable v hρ).hasSum.mul_left 2) fun n => ?_
  rw [← mul_sub, norm_mul]
  have h2 : ‖(AddCircle.fourier n (x : 𝕋) : ℂ) - AddCircle.fourier n (y : 𝕋)‖ ≤
      2 * min 1 (|(n : ℝ)| * ρ) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min ?_ ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_fourier_eq, norm_fourier_eq]; norm_num
    · refine (norm_fourier_sub_le n x y).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (n : ℝ)),
        mul_nonneg (abs_nonneg (n : ℝ)) hρ]
  calc _ ≤ ‖coeff v n‖ * (2 * min 1 (|(n : ℝ)| * ρ)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- The derivative of `x ↦ exp (c x)` on the real line, `c` complex, is `c exp (c x)`. -/
theorem deriv_exp_real (c : ℂ) : deriv (fun x : ℝ => Complex.exp (c * x)) =
    fun x : ℝ => c * Complex.exp (c * x) := by
  funext x
  have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c x := by
    simpa using (hasDerivAt_id x).ofReal_comp.const_mul c
  rw [h1.cexp.deriv]; ring

/-- (2.7) Near a point an element of the Wiener algebra is close to a constant, in norm: for
`ρ ≤ 1 / 2` some `χ` with `‖χ‖_A ≤ C` is `1` for `|x - x₀| ≤ ρ` and has
`‖χ (v - v(x₀))‖_A ≤ C osc v ρ`. The constant `C` is absolute. -/
theorem exists_near : ∃ C : ℝ, 0 < C ∧ ∀ (v : Wiener) (x₀ ρ : ℝ), 0 < ρ → ρ ≤ 1 / 2 →
    ∃ χ : Wiener, wnorm χ ≤ C ∧ (∀ x : ℝ, |x - x₀| ≤ ρ → ev χ (x : 𝕋) = 1) ∧
      wnorm (χ * (v - algebraMap ℂ Wiener (ev v (x₀ : 𝕋)))) ≤ C * osc v ρ := by
  obtain ⟨B, hB, hW⟩ := exists_isWindow (step2 2 1) (-2) 4 (by norm_num) (step2_contDiff 2 1)
    fun x hx => step2_zero (by norm_num) (by
      by_contra h; push Not at h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩)
  obtain ⟨C, hC, hE⟩ := exists_wiener_of_isWindow
  refine ⟨C * (64 * B), by positivity, fun v x₀ ρ hρ hρ' => ?_⟩
  have hpi := Real.pi_gt_three
  have w0 := hW.rescale x₀ ρ hρ
  obtain ⟨χ, nχ, eχ, -⟩ := hE _ _ _ B 0 (by positivity) (by linarith) w0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at eχ
  have hχ1 : wnorm χ ≤ C * (64 * B) := nχ.trans (by nlinarith [mul_pos hC hB])
  -- the single frequencies
  have single : ∀ n : ℤ, ∃ g : Wiener, wnorm g ≤ C * (64 * B) * min 1 (|(n : ℝ)| * ρ) ∧
      ∀ x : 𝕋, ev g x = ev χ x * (AddCircle.fourier n x - AddCircle.fourier n (x₀ : 𝕋)) := by
    intro n
    by_cases hn : 1 ≤ |(n : ℝ)| * ρ
    · obtain ⟨e, h1, h2, -⟩ := exists_character n
      refine ⟨χ * (e + (-(AddCircle.fourier n (x₀ : 𝕋) : ℂ)) • 1), ?_, fun x => ?_⟩
      · rw [min_eq_left hn, mul_one]
        refine (wnorm_mul_le _ _).trans ?_
        have : wnorm (e + (-(AddCircle.fourier n (x₀ : 𝕋) : ℂ)) • (1 : Wiener)) ≤ 2 := by
          refine (wnorm_add_le _ _).trans ?_
          obtain ⟨e0, q1, q2, -⟩ := exists_character 0
          have : (1 : Wiener) = e0 := ev_ext fun x => by rw [q2 x, AddCircle.fourier_zero, ev_one]
          rw [wnorm_smul, norm_neg, norm_fourier_eq, h1, this, q1]; norm_num
        calc _ ≤ C * B * 2 := mul_le_mul nχ this (wnorm_nonneg _) (by positivity)
          _ ≤ _ := by nlinarith [mul_pos hC hB]
      · rw [ev_mul, ev_add, ev_smul, h2, ev_one]; ring
    · push Not at hn
      set r : ℝ → ℂ := fun x =>
        Complex.exp ((n * Complex.I) * x) - AddCircle.fourier n (x₀ : 𝕋) with hr
      have r_eq : ∀ x : ℝ, r x =
          AddCircle.fourier n (x : 𝕋) - AddCircle.fourier n (x₀ : 𝕋) := fun x => by
        simp only [hr]; rw [fourier_coe_two_pi n x, mul_right_comm]
      have rc : ContDiff ℝ 2 r := by
        have : ContDiff ℝ 2 fun x : ℝ => (n * Complex.I) * (x : ℂ) :=
          contDiff_const.mul Complex.ofRealCLM.contDiff
        exact this.cexp.sub contDiff_const
      have hexp : ∀ x : ℝ, ‖Complex.exp ((n * Complex.I) * x)‖ = 1 := fun x => by
        rw [show (n * Complex.I) * (x : ℂ) = ((n * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hnI : ‖(n : ℂ) * Complex.I‖ = |(n : ℝ)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
      have d1 : deriv r = fun x : ℝ => (n * Complex.I) * Complex.exp ((n * Complex.I) * x) := by
        rw [hr]; funext x; rw [deriv_sub_const]; exact congrFun (deriv_exp_real _) x
      have d2 : ∀ x : ℝ, deriv (deriv r) x =
          (n * Complex.I) * ((n * Complex.I) * Complex.exp ((n * Complex.I) * x)) := by
        intro x; rw [d1, deriv_const_mul_field, congrFun (deriv_exp_real _) x]
      set A := |(n : ℝ)| with hA
      have hA0 : 0 ≤ A := abs_nonneg _
      have w1 := w0.mul (M := 16 * (A * ρ)) (by positivity) rc
        (fun x hx => by
          rw [r_eq]
          refine (norm_fourier_sub_le n x x₀).trans ?_
          have : |x - x₀| ≤ 2 * ρ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          nlinarith [mul_le_mul_of_nonneg_left this hA0, mul_nonneg hA0 hρ.le])
        (fun x _ => by
          rw [d1, norm_mul, hexp, hnI, mul_one, le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg hA0 hρ.le])
        (fun x _ => by
          rw [d2, norm_mul, norm_mul (_ * _) (Complex.exp _), hexp, hnI, mul_one,
            le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg hA0 hρ.le])
      obtain ⟨g, ng, eg, -⟩ := hE _ _ _ _ 0 (by positivity) (by linarith) w1
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at eg
      refine ⟨g, ng.trans (le_of_eq ?_), fun x => ?_⟩
      · rw [min_eq_right hn.le]; ring
      · obtain ⟨y, hy, rfl⟩ := exists_rep (x₀ + ρ * -2) x
        rw [eg y hy, eχ y hy, r_eq]
  choose g ng eg using single
  obtain ⟨G, nG, eG, -⟩ := exists_wiener_sum (fun n : ℤ => coeff v n • g n)
    (fun n => (C * (64 * B)) * (‖coeff v n‖ * min 1 (|(n : ℝ)| * ρ)))
    ((osc_summable v hρ.le).mul_left _) fun n => by
      rw [wnorm_smul]
      calc _ ≤ ‖coeff v n‖ * (C * (64 * B) * min 1 (|(n : ℝ)| * ρ)) :=
            mul_le_mul_of_nonneg_left (ng n) (norm_nonneg _)
        _ = _ := by ring
  refine ⟨χ, hχ1, fun x hx => ?_, ?_⟩
  · have hx' := abs_le.mp hx
    rw [eχ x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩]
    refine step2_one ?_ ?_
    · rw [le_div_iff₀ hρ]; linarith [hx'.1]
    · rw [div_le_iff₀ hρ]; linarith [hx'.2]
  · have : χ * (v - algebraMap ℂ Wiener (ev v (x₀ : 𝕋))) = G := by
      refine ev_ext fun x => ?_
      have h1 := ((hasSum_ev v x).sub (hasSum_ev v (x₀ : 𝕋))).mul_left (ev χ x)
      have h2 := eG x
      have h3 : (fun n : ℤ => ev (coeff v n • g n) x) =
          fun n => ev χ x * (coeff v n * AddCircle.fourier n x -
            coeff v n * AddCircle.fourier n (x₀ : 𝕋)) := by
        funext n; rw [ev_smul, eg]; ring
      rw [h3] at h2
      rw [ev_mul, ev_sub]
      exact h1.unique h2
    rw [this]
    refine nG.trans (le_of_eq ?_)
    rw [tsum_mul_left]; rfl

end Uniq
