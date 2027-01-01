/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.CurvaturePower.Curve
import Mathlib.Analysis.Convex.Deriv

/-!
# Local improvement at nowhere-zero curvature

For `m < -1` and second derivative nonzero throughout the closed interval, there are competitors
of greater energy with the same ends and end tangents, arbitrarily close even in second derivative.
The gain comes from the uniform convexity of the power `-m > 1`.
-/

@[expose] public section

namespace CurvaturePower

open Real MeasureTheory Set

variable {a b : ℝ}

/-- The powers above the first are convex, with a measure of it on an interval. -/
theorem exists_gain {n A B : ℝ} (hn : 1 < n) (hA : 0 < A) (hB : 0 < B) : ∃ c, 0 < c ∧ ∀ q u : ℝ,
    A ≤ |q| - |u| → |q| + |u| ≤ B →
      2 * |q| ^ n + 2 * c * u ^ 2 ≤ |q + u| ^ n + |q - u| ^ n := by
  set c := n * (n - 1) * min (A ^ (n - 2)) (B ^ (n - 2)) / 2 with hc
  have hc0 : 0 < c := by
    have h1 : 0 < min (A ^ (n - 2)) (B ^ (n - 2)) := lt_min (by positivity) (by positivity)
    have h2 := sub_pos.2 hn
    positivity
  have hconv : ConvexOn ℝ (Icc A B) fun t ↦ t ^ n - c * t ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc A B)
      (f' := fun t ↦ n * t ^ (n - 1) - c * (2 * t))
      (f'' := fun t ↦ n * ((n - 1) * t ^ (n - 1 - 1)) - c * 2) ?_ ?_ ?_ ?_
    · exact (continuousOn_id.rpow_const fun x _ ↦ Or.inr (by linarith)).sub (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      have h0 : t ≠ 0 := (hA.trans ht.1).ne'
      have h := (hasDerivAt_rpow_const (p := n) (Or.inl h0)).sub ((hasDerivAt_pow 2 t).const_mul c)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp
    · intro t ht
      rw [interior_Icc] at ht
      have h0 : t ≠ 0 := (hA.trans ht.1).ne'
      have h := ((hasDerivAt_rpow_const (p := n - 1) (Or.inl h0)).const_mul n).sub
        (((hasDerivAt_id' t).const_mul 2).const_mul c)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp
    · intro t ht
      rw [interior_Icc] at ht
      have h0 : 0 < t := hA.trans ht.1
      have h1 : min (A ^ (n - 2)) (B ^ (n - 2)) ≤ t ^ (n - 2) := by
        rcases le_total 2 n with h | h
        · exact (min_le_left _ _).trans (rpow_le_rpow hA.le ht.1.le (by linarith))
        · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos h0 ht.2.le (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by linarith) (by linarith) : 0 ≤ n * (n - 1))
      rw [show n - 1 - 1 = n - 2 by ring, hc]
      linarith
  have key (t v : ℝ) (h1 : A ≤ t - |v|) (h2 : t + |v| ≤ B) :
      2 * t ^ n + 2 * c * v ^ 2 ≤ (t + v) ^ n + (t - v) ^ n := by
    have hv := abs_le.1 (le_refl |v|)
    have h := hconv.2 (x := t + v) (y := t - v) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1 / 2 * (t + v) + 1 / 2 * (t - v) = t by ring] at h
    linarith
  refine ⟨c, hc0, fun q u h1 h2 ↦ ?_⟩
  have hu := abs_le.1 (le_refl |u|)
  rcases abs_cases q with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at h1 h2 ⊢
    rw [abs_of_pos (by linarith : 0 < q + u), abs_of_pos (by linarith : 0 < q - u)]
    exact key q u h1 h2
  · rw [e] at h1 h2 ⊢
    rw [abs_of_neg (by linarith : q + u < 0), abs_of_neg (by linarith : q - u < 0)]
    have h := key (-q) u h1 h2
    rw [show -(q + u) = -q - u by ring, show -(q - u) = -q + u by ring]
    linarith

/-- For `m < −1`, a curve whose second derivative is nonzero throughout the closed interval has
competitors of greater energy with the same ends and end tangents, arbitrarily close in ordinates,
slopes and second derivatives. -/
theorem exists_near_energy_gt_of_ne_zero (hab : a < b) {m : ℝ} (hm : m < -1) (γ : Curve a b)
    (hq : ∀ x ∈ Icc a b, γ.q x ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ' : Curve a b, SameEnds γ γ' ∧ (∀ x ∈ Icc a b, |γ'.y x - γ.y x| ≤ δ ∧
      |γ'.p x - γ.p x| ≤ δ ∧ |γ'.q x - γ.q x| ≤ δ) ∧ energy m γ < energy m γ' := by
  obtain ⟨P, hP0, hP⟩ := exists_bound γ.continuousOn_slope
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound γ.cq
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) γ.cq.abs
  have hL := sub_pos.2 hab
  set q₀ := |γ.q x₀| with hq₀
  have hq0 : 0 < q₀ := abs_pos.2 (hq x₀ hx₀)
  set η := min δ (q₀ / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by positivity)
  obtain ⟨c, hc0, hc⟩ := exists_gain (n := -m) (A := q₀ / 2) (B := Q + η) (by linarith)
    (by positivity)
    (by positivity)
  set w : ℝ := (1 + P ^ 2) ^ ((3 * m + 1) / 2) with hw
  have hw0 : 0 < w := by positivity
  set G := w * (2 * c * η ^ 2) * ((b - a) / 2) with hG
  have hG0 : 0 < G := by positivity
  -- the loss through the change of the slopes
  have ht : Filter.Tendsto (fun k ↦ (1 + η / frequency a b k) ^ (3 * m + 1) * (2 * energy m γ + G))
      Filter.atTop (nhds (2 * energy m γ + G)) := by
    have h1 : Filter.Tendsto (fun k ↦ 1 + η / frequency a b k) Filter.atTop (nhds 1) := by
      simpa using ((tendsto_frequency hab).const_div_atTop η).const_add 1
    have h2 := (h1.rpow_const (p := 3 * m + 1) (Or.inl one_ne_zero)).mul_const (2 * energy m γ + G)
    rwa [one_rpow, one_mul] at h2
  obtain ⟨k, hk, hk2⟩ :=
    ((ht.eventually_const_lt (by linarith : 2 * energy m γ < 2 * energy m γ + G)).and
    ((tendsto_frequency hab).eventually_ge_atTop 2)).exists
  set ω := frequency a b k with hω
  have hω0 : 0 < ω := frequency_pos hab k
  set lam := (1 + η / ω) ^ (3 * m + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  set γ₁ := γ.wave (η / ω) ω hω0.ne' with hγ₁
  set γ₂ := γ.wave (-(η / ω)) ω hω0.ne' with hγ₂
  have hηω : η / ω ≤ η := div_le_self hη0.le (by linarith)
  have near (A : ℝ) (hA : |A| = η / ω) : ∀ x ∈ Icc a b,
      |(γ.wave A ω hω0.ne').y x - γ.y x| ≤ δ ∧ |(γ.wave A ω hω0.ne').p x - γ.p x| ≤ δ ∧
        |(γ.wave A ω hω0.ne').q x - γ.q x| ≤ δ := by
    intro x _
    have h1 := neg_one_le_cos (ω * (x - a))
    have h2 := cos_le_one (ω * (x - a))
    have hd : η ≤ δ := min_le_left _ _
    simp only [Curve.wave, add_sub_cancel_left]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_div, abs_mul, hA, abs_of_pos hω0, abs_of_nonneg (by linarith : 0 ≤ 1 - cos _),
        div_le_iff₀ hω0]
      have h3 : η / ω * (1 - cos (ω * (x - a))) ≤ δ * 2 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) hδ.le
      nlinarith
    · rw [abs_mul, hA]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (by linarith)
    · rw [abs_mul, abs_mul, hA, abs_of_pos hω0, div_mul_cancel₀ _ hω0.ne']
      exact (mul_le_of_le_one_right hη0.le (abs_cos_le_one _)).trans hd
  -- the slope factor
  have slope (p v : ℝ) (hv : |v| ≤ η / ω) :
      lam * (1 + p ^ 2) ^ ((3 * m + 1) / 2) ≤ (1 + (p + v) ^ 2) ^ ((3 * m + 1) / 2) := by
    have h1 : 1 + (p + v) ^ 2 ≤ (1 + η / ω) ^ 2 * (1 + p ^ 2) := by
      have h2 : 1 + (p + v) ^ 2 ≤ (1 + |v|) ^ 2 * (1 + p ^ 2) := by
        have h3 : p * v ≤ |p| * |v| := (le_abs_self _).trans (abs_mul p v).le
        have h4 : |p| ≤ 1 + p ^ 2 := by nlinarith [sq_abs p, sq_nonneg (|p| - 1), abs_nonneg p]
        have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg v)
        have h6 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
        nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg |v|)]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : (3 * m + 1) / 2 ≤ 0)
    rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)] at h2
    convert h2 using 3
    push_cast
    ring
  have hle : ∀ x ∈ Icc a b, lam * (2 * density m (γ.p x) (γ.q x) +
      w * (2 * c * η ^ 2) * cos (ω * (x - a)) ^ 2) ≤
        density m (γ₁.p x) (γ₁.q x) + density m (γ₂.p x) (γ₂.q x) := by
    intro x hx
    simp only [hγ₁, hγ₂, Curve.wave, density]
    set s := sin (ω * (x - a))
    set co := cos (ω * (x - a))
    have hs1 : |s| ≤ 1 := abs_sin_le_one _
    have hc1 : |co| ≤ 1 := abs_cos_le_one _
    have e1 : η / ω * ω * co = η * co := by field_simp
    have e2 : -(η / ω) * ω * co = -(η * co) := by field_simp
    have hu : |η * co| ≤ η := by
      rw [abs_mul, abs_of_pos hη0]
      exact mul_le_of_le_one_right hη0.le hc1
    have hv : |η / ω * s| ≤ η / ω := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < η / ω)]
      exact mul_le_of_le_one_right (by positivity) hs1
    have hv' : |-(η / ω) * s| ≤ η / ω := by rwa [neg_mul, abs_neg]
    have hη2 : η ≤ q₀ / 2 := min_le_right _ _
    have hqx : q₀ ≤ |γ.q x| := hmin hx
    have g := hc (γ.q x) (η * co) (by linarith) (by linarith [hQ x hx])
    have s1 := slope (γ.p x) _ hv
    have s2 := slope (γ.p x) _ hv'
    have hwx : w ≤ (1 + γ.p x ^ 2) ^ ((3 * m + 1) / 2) := by
      refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have := sq_le_sq' (abs_le.1 (hP x hx)).1 (abs_le.1 (hP x hx)).2
      linarith
    rw [e1, e2, ← sub_eq_add_neg (γ.q x)]
    set W := (1 + γ.p x ^ 2) ^ ((3 * m + 1) / 2)
    set X := |γ.q x + η * co| ^ (-m)
    set Y := |γ.q x - η * co| ^ (-m)
    have hX : 0 ≤ X := by positivity
    have hY : 0 ≤ Y := by positivity
    have hW : 0 < W := by positivity
    have t1 := mul_le_mul_of_nonneg_right s1 hX
    have t2 := mul_le_mul_of_nonneg_right s2 hY
    have t3 := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ lam * W)
    have t4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwx
      (by positivity : 0 ≤ 2 * c * (η * co) ^ 2)) hlam0.le
    calc lam * (2 * (W * |γ.q x| ^ (-m)) + w * (2 * c * η ^ 2) * co ^ 2)
        = lam * W * (2 * |γ.q x| ^ (-m)) + lam * (w * (2 * c * (η * co) ^ 2)) := by ring
      _ ≤ lam * W * (2 * |γ.q x| ^ (-m)) + lam * (W * (2 * c * (η * co) ^ 2)) := by linarith
      _ = lam * W * (2 * |γ.q x| ^ (-m) + 2 * c * (η * co) ^ 2) := by ring
      _ ≤ lam * W * (X + Y) := t3
      _ = lam * W * X + lam * W * Y := by ring
      _ ≤ _ := add_le_add t1 t2
  have hm0 : m < 0 := by linarith
  have i0 := γ.integrable hab.le hm0
  have i1 := γ₁.integrable hab.le hm0
  have i2 := γ₂.integrable hab.le hm0
  have i3 : IntervalIntegrable (fun x ↦ w * (2 * c * η ^ 2) * cos (ω * (x - a)) ^ 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hab.le (((i0.const_mul 2).add i3).const_mul lam)
    (i1.add i2) hle
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i0.const_mul 2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_wave hab k, ← hG] at h
  change lam * (2 * energy m γ + G) ≤ energy m γ₁ + energy m γ₂ at h
  have hp : 0 < η / ω := by positivity
  rcases lt_or_ge (energy m γ) (energy m γ₁) with h1 | h1
  · exact ⟨γ₁, wave_ends hab γ _ k, near _ (abs_of_pos hp), h1⟩
  · exact ⟨γ₂, wave_ends hab γ _ k, near _ (by rw [abs_neg, abs_of_pos hp]), by linarith⟩

end CurvaturePower
