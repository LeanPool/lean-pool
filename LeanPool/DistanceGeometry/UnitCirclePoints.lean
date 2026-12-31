/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.LinearCombination

/-!
# Three points of the unit circle with a prescribed sum

For complex numbers `a`, `b`, `c` of modulus one, `‖a + b + c‖ < 1` holds exactly when the sines of
the angles from `b` to `a`, from `c` to `b` and from `a` to `c` have the same sign
(`DistanceGeometry.chordSine_mul_pos_iff`). Conversely, for `‖σ‖ < 1` and `‖w‖ = 1` the cubic
`z³ - σz² + w (conj σ) z - w` has three different roots, all on the unit circle
(`DistanceGeometry.exists_unit_roots`): on the circle the equation says that the continuous function
`3t - 2 arg (1 - conj σ exp (it))` equals `arg w` modulo `2π`, and this function grows by `6π` in
one turn.

These facts are used in `LeanPool.DistanceGeometry.TriangleFromCenters`.
-/

@[expose] public section

open Complex ComplexConjugate

namespace DistanceGeometry

/-! ### Two inequalities between cosines -/

/-- If `cos x + cos y + cos (x + y) < -1`, then `sin x` and `sin y` have the same sign. -/
theorem sine_mul_sine_pos {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (hc : c + c' + (c * c' - s * s') < -1) : 0 < s * s' := by
  have h1 : 0 ≤ 1 + c := by nlinarith [sq_nonneg s]
  have h2 : 0 ≤ 1 + c' := by nlinarith [sq_nonneg s']
  nlinarith [mul_nonneg h1 h2]

/-- If `sin x`, `sin y` and `-sin (x + y)` have the same sign, then
`cos x + cos y + cos (x + y) < -1`. -/
theorem cosine_sum_lt_neg_one {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (h1 : 0 < s * s') (h2 : 0 < s' * -(s * c' + c * s')) :
    c + c' + (c * c' - s * s') < -1 := by
  have h3 : s * s' * c' + s' ^ 2 * c < 0 := by linarith
  have h4 : s ^ 2 * c' + s * s' * c < 0 := by
    have : 0 < s' ^ 2 := by
      have : s' ≠ 0 := by rintro rfl; simp at h1
      positivity
    have h5 : s' ^ 2 * (s ^ 2 * c' + s * s' * c) = s * s' * (s * s' * c' + s' ^ 2 * c) := by ring
    have h6 : s * s' * (s * s' * c' + s' ^ 2 * c) < 0 := mul_neg_of_pos_of_neg h1 h3
    by_contra! h7
    nlinarith [mul_nonneg this.le h7]
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs' : s' ^ 2 = 1 - c' ^ 2 := by linarith
  have hP : (s * s') ^ 2 = (1 - c ^ 2) * (1 - c' ^ 2) := by rw [mul_pow, hs, hs']
  have hs0 : 0 < 1 - c ^ 2 := by
    rw [← hs]; have : s ≠ 0 := by rintro rfl; simp at h1
    positivity
  have hs0' : 0 < 1 - c' ^ 2 := by
    rw [← hs']; have : s' ≠ 0 := by rintro rfl; simp at h1
    positivity
  have hc1 : 0 < 1 + c := by nlinarith
  have hc2 : 0 < 1 + c' := by nlinarith
  have hcc : c + c' < 0 := by
    by_contra! h0
    rw [hs'] at h3
    rw [hs] at h4
    rcases le_total 0 c with hc | hc
    · have h8 : 0 < -c' := by nlinarith
      have h9 : (1 - c' ^ 2) * c < s * s' * -c' := by linarith
      have h10 := pow_lt_pow_left₀ h9 (by positivity) two_ne_zero
      rw [mul_pow, mul_pow, hP] at h10
      have h11 : (1 - c' ^ 2) * ((1 - c' ^ 2) * c ^ 2) < (1 - c' ^ 2) * ((1 - c ^ 2) * c' ^ 2) := by
        linarith
      have := lt_of_mul_lt_mul_left h11 hs0'.le
      nlinarith
    · have h8 : 0 < -c := by
        rcases hc.lt_or_eq with h | h
        · linarith
        · subst h; nlinarith
      have h9 : (1 - c ^ 2) * c' < s * s' * -c := by linarith
      have h10 := pow_lt_pow_left₀ h9 (by nlinarith) two_ne_zero
      rw [mul_pow, mul_pow, hP] at h10
      have h11 : (1 - c ^ 2) * ((1 - c ^ 2) * c' ^ 2) < (1 - c ^ 2) * ((1 - c' ^ 2) * c ^ 2) := by
        linarith
      have := lt_of_mul_lt_mul_left h11 hs0.le
      nlinarith
  have : (1 + c) * (1 + c') < s * s' := by
    refine lt_of_pow_lt_pow_left₀ 2 h1.le ?_
    rw [hP]
    have : 0 < (1 + c) * (1 + c') := by positivity
    nlinarith
  linarith

/-! ### Three points of the unit circle -/

/-- The sine of the angle from `v` to `u`, for `u` and `v` on the unit circle. -/
noncomputable def chordSine (u v : ℂ) : ℝ := (u * conj v).im

theorem mul_conj_eq_one {a : ℂ} (h : ‖a‖ = 1) : a * conj a = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, h]; simp

theorem sq_sub_sq_eq_chordSine {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    a ^ 2 - b ^ 2 = a * b * (2 * chordSine a b * Complex.I) := by
  have h : (2 * chordSine a b * Complex.I : ℂ) = a * conj b - conj a * b := by
    have := sub_conj (a * conj b)
    simp only [map_mul, conj_conj] at this
    rw [this, chordSine]; push_cast; ring
  rw [h]
  linear_combination (-a ^ 2) * mul_conj_eq_one hb + b ^ 2 * mul_conj_eq_one ha

theorem norm_sq_sub_sq_eq_chordSine {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a ^ 2 - b ^ 2‖ = 2 * |chordSine a b| := by
  rw [sq_sub_sq_eq_chordSine ha hb]; simp [ha, hb]

theorem re_sq_add_chordSine_sq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (a * conj b).re ^ 2 + chordSine a b ^ 2 = 1 := by
  have := normSq_eq_norm_sq (a * conj b)
  rw [normSq_apply, norm_mul, norm_conj, ha, hb] at this
  rw [chordSine]; linarith

theorem chordSine_third {a b c : ℂ} (hb : ‖b‖ = 1) :
    (c * conj a).re = (a * conj b).re * (b * conj c).re - chordSine a b * chordSine b c ∧
    chordSine c a = -(chordSine a b * (b * conj c).re + (a * conj b).re * chordSine b c) := by
  have h : c * conj a = conj ((a * conj b) * (b * conj c)) := by
    simp only [map_mul, conj_conj]
    linear_combination (-c * conj a) * mul_conj_eq_one hb
  constructor
  · rw [h, conj_re, mul_re, chordSine, chordSine]
  · rw [chordSine, h, conj_im, mul_im, chordSine, chordSine]; ring

theorem norm_add_add_sq {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a + b + c‖ ^ 2 = 3 + 2 * ((a * conj b).re + (b * conj c).re + (c * conj a).re) := by
  have h1 := normSq_eq_norm_sq a
  have h2 := normSq_eq_norm_sq b
  have h3 := normSq_eq_norm_sq c
  rw [ha, normSq_apply] at h1
  rw [hb, normSq_apply] at h2
  rw [hc, normSq_apply] at h3
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, add_im, mul_re, conj_re, conj_im]
  linarith

/-- The three sines have one sign exactly when `‖a + b + c‖ < 1`. -/
theorem chordSine_mul_pos_iff {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    (0 < chordSine a b * chordSine b c ∧ 0 < chordSine b c * chordSine c a) ↔ ‖a + b + c‖ < 1 := by
  have h0 : ‖a + b + c‖ < 1 ↔ ‖a + b + c‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).symm
  rw [h0, norm_add_add_sq ha hb hc]
  constructor
  · rintro ⟨h1, h2⟩
    have := cosine_sum_lt_neg_one (re_sq_add_chordSine_sq ha hb) (re_sq_add_chordSine_sq hb hc) h1
      (by rw [← (chordSine_third hb).2]; exact h2)
    rw [(chordSine_third (a := a) (c := c) hb).1]; linarith
  · intro h
    refine ⟨sine_mul_sine_pos (re_sq_add_chordSine_sq ha hb) (re_sq_add_chordSine_sq hb hc) ?_,
      sine_mul_sine_pos (re_sq_add_chordSine_sq hb hc) (re_sq_add_chordSine_sq hc ha) ?_⟩
    · rw [← (chordSine_third hb).1]; linarith
    · rw [← (chordSine_third hc).1]; linarith

/-! ### The cubic whose three roots are on the unit circle -/

/-- For `‖σ‖ < 1` and `‖w‖ = 1` the roots of `z³ - σz² + w (conj σ) z - w` are three different
points of the unit circle. -/
theorem exists_unit_roots {σ w : ℂ} (hσ : ‖σ‖ < 1) (hw : ‖w‖ = 1) :
    ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a + b + c = σ ∧
      a * b + b * c + c * a = w * conj σ ∧ a * b * c = w := by
  let g : ℝ → ℂ := fun t ↦ 1 - conj σ * exp (t * Complex.I)
  have hre (t : ℝ) : 0 < (g t).re := by
    have h1 : ‖conj σ * exp (t * Complex.I)‖ < 1 := by simpa [norm_exp_ofReal_mul_I] using hσ
    have h2 := (abs_le.1 (abs_re_le_norm (conj σ * exp (t * Complex.I)))).2
    simp only [g, sub_re, one_re]; linarith
  let F : ℝ → ℝ := fun t ↦ 3 * t - 2 * arg (g t)
  have hF : Continuous F := by
    refine (continuous_const.mul continuous_id).sub (continuous_const.mul ?_)
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    exact (continuousAt_arg (Or.inl (hre t))).comp (by fun_prop)
  have hper : F (2 * Real.pi) = F 0 + 6 * Real.pi := by
    have : g (2 * Real.pi) = g 0 := by simp [g, exp_two_pi_mul_I]
    simp only [F, this]; ring
  have hroot (t : ℝ) (k : ℤ) (h : F t = arg w + k * (2 * Real.pi)) :
      exp (t * Complex.I) ^ 3 - σ * exp (t * Complex.I) ^ 2 +
        w * conj σ * exp (t * Complex.I) - w = 0 := by
    set z := exp (t * Complex.I) with hz
    have hz1 : ‖z‖ = 1 := norm_exp_ofReal_mul_I t
    have e1 : exp (F t * Complex.I) = w := by
      rw [h]
      have : ((arg w + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          arg w * Complex.I + k * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      have := norm_mul_exp_arg_mul_I w
      rwa [hw, ofReal_one, one_mul] at this
    have e2 : exp (F t * Complex.I) * exp (arg (g t) * Complex.I) ^ 2 = z ^ 3 := by
      rw [hz, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
      congr 1; simp only [F]; push_cast; ring
    have e3 := norm_mul_exp_arg_mul_I (g t)
    have e4 : g t * conj (g t) = (‖g t‖ : ℂ) ^ 2 := by
      rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    have hg0 : g t ≠ 0 := fun h0 ↦ by have := hre t; simp [h0] at this
    have e5 : w * g t = z ^ 3 * conj (g t) := by
      apply mul_left_cancel₀ hg0
      rw [e1] at e2
      calc g t * (w * g t) = w * (g t) ^ 2 := by ring
        _ = w * (‖g t‖ * exp (arg (g t) * Complex.I)) ^ 2 := by rw [e3]
        _ = (‖g t‖ : ℂ) ^ 2 * (w * exp (arg (g t) * Complex.I) ^ 2) := by ring
        _ = g t * (z ^ 3 * conj (g t)) := by rw [e2, ← e4]; ring
    have e6 : conj (g t) = 1 - σ * conj z := by simp [g, hz]
    have e7 : g t = 1 - conj σ * z := rfl
    rw [e6, e7] at e5
    linear_combination -e5 + σ * z ^ 2 * mul_conj_eq_one hz1
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (Real.two_pi_pos) (arg w) (F 0)
  rw [zsmul_eq_mul] at hn
  have hpi := Real.pi_pos
  have hex (k : ℤ) (h0 : 0 ≤ k) (h2 : k ≤ 2) :
      ∃ t ∈ Set.Ico 0 (2 * Real.pi), F t = arg w + (n + k : ℤ) * (2 * Real.pi) := by
    have k0 : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast h2
    have hv : arg w + (n + k : ℤ) * (2 * Real.pi) ∈ Set.Ico (F 0) (F (2 * Real.pi)) := by
      rw [hper]; push_cast
      constructor <;> nlinarith [hn.1, hn.2]
    exact intermediate_value_Ico Real.two_pi_pos.le hF.continuousOn hv
  have hinj {s t : ℝ} (hs : s ∈ Set.Ico 0 (2 * Real.pi)) (ht : t ∈ Set.Ico 0 (2 * Real.pi))
      (h : exp (s * Complex.I) = exp (t * Complex.I)) : s = t := by
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
    have h1 : s = t + m * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    have h2 : (m : ℝ) < 1 := by nlinarith [hs.2, ht.1]
    have h3 : (-1 : ℝ) < m := by nlinarith [hs.1, ht.2]
    have : m = 0 := by
      have h4 : m < 1 := by exact_mod_cast h2
      have h5 : -1 < m := by exact_mod_cast h3
      omega
    simp [h1, this]
  obtain ⟨r, hr, hr'⟩ := hex 0 le_rfl (by norm_num)
  obtain ⟨s, hs, hs'⟩ := hex 1 (by norm_num) (by norm_num)
  obtain ⟨t, ht, ht'⟩ := hex 2 (by norm_num) le_rfl
  have za := hroot r _ hr'
  have zb := hroot s _ hs'
  have zc := hroot t _ ht'
  push_cast at hr' hs' ht'
  have hab : exp (r * Complex.I) - exp (s * Complex.I) ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [hinj hr hs h] at hr'; linarith
  have hbc : exp (s * Complex.I) - exp (t * Complex.I) ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [hinj hs ht h] at hs'; linarith
  have hac : exp (r * Complex.I) - exp (t * Complex.I) ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [hinj hr ht h] at hr'; linarith
  refine ⟨exp (r * Complex.I), exp (s * Complex.I), exp (t * Complex.I), norm_exp_ofReal_mul_I r,
    norm_exp_ofReal_mul_I s, norm_exp_ofReal_mul_I t, ?_⟩
  generalize exp (r * Complex.I) = a at *
  generalize exp (s * Complex.I) = b at *
  generalize exp (t * Complex.I) = c at *
  have d1 : a ^ 2 + a * b + b ^ 2 - σ * (a + b) + w * conj σ = 0 := by
    apply mul_left_cancel₀ hab; linear_combination za - zb
  have d2 : b ^ 2 + b * c + c ^ 2 - σ * (b + c) + w * conj σ = 0 := by
    apply mul_left_cancel₀ hbc; linear_combination zb - zc
  have d3 : a + b + c = σ := by
    apply mul_left_cancel₀ hac; linear_combination d1 - d2
  have d4 : a * b + b * c + c * a = w * conj σ := by
    linear_combination (a + b) * d3 - d1
  exact ⟨d3, d4, by linear_combination za - a ^ 2 * d3 + a * d4⟩

end DistanceGeometry
