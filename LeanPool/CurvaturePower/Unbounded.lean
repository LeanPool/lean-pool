/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.CurvaturePower.Curve

/-!
# The integral has no greatest value

For `m < -1` it is as great as one likes as near as one likes to any curve, in ordinates and slopes
(`exists_near_energy_gt`). For `-1/2 < m < 0` it is as great as one likes among all the curves with
given ends and end tangents (`exists_energy_gt_of_neg`).
-/

@[expose] public section

namespace CurvaturePower

open Real MeasureTheory Set

variable {a b : ℝ}

/-- For `m < −1`: near any curve, in ordinates and slopes, and with the same ends and
end tangents, there are curves on which `∫ rᵐ ds` is as great as one likes. -/
theorem exists_near_energy_gt (hab : a < b) {m : ℝ} (hm : m < -1) (γ : Curve a b) (M : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ γ' : Curve a b, SameEnds γ γ' ∧
      (∀ x ∈ Icc a b, |γ'.y x - γ.y x| ≤ δ ∧ |γ'.p x - γ.p x| ≤ δ) ∧ M < energy m γ' := by
  obtain ⟨P, hP0, hP⟩ := exists_bound γ.continuousOn_slope
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound γ.cq
  have hL := sub_pos.2 hab
  set w : ℝ := (1 + (P + δ) ^ 2) ^ ((3 * m + 1) / 2) with hw
  have hw0 : 0 < w := by positivity
  have ht := ((tendsto_frequency hab).const_mul_atTop
    (by positivity : 0 < w * (δ * (b - a) / 2))).eventually_gt_atTop (M + w * ((Q + 1) * (b - a)))
  obtain ⟨k, hk, hk2⟩ := (ht.and ((tendsto_frequency hab).eventually_ge_atTop 2)).exists
  set ω := frequency a b k with hω
  have hω0 : 0 < ω := frequency_pos hab k
  refine ⟨γ.wave δ ω hω0.ne', wave_ends hab γ δ k, fun x _ ↦ ⟨?_, ?_⟩, ?_⟩
  · have h1 := neg_one_le_cos (ω * (x - a))
    have h2 := cos_le_one (ω * (x - a))
    simp only [Curve.wave, add_sub_cancel_left]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hδ.le (by linarith)) hω0.le), div_le_iff₀ hω0]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  · simp only [Curve.wave, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_sin_le_one _)
  · have hle : ∀ x ∈ Icc a b, w * (δ * ω * cos (ω * (x - a)) ^ 2 - (Q + 1)) ≤
        density m ((γ.wave δ ω hω0.ne').p x) ((γ.wave δ ω hω0.ne').q x) := by
      intro x hx
      simp only [Curve.wave, density]
      set s := sin (ω * (x - a)) with hs
      set c := cos (ω * (x - a)) with hc
      have hs1 : |s| ≤ 1 := abs_sin_le_one _
      have hc1 : |c| ≤ 1 := abs_cos_le_one _
      have h1 : |γ.p x + δ * s| ≤ P + δ := by
        refine (abs_add_le _ _).trans (add_le_add (hP x hx) ?_)
        rw [abs_mul, abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le hs1
      have h2 : w ≤ (1 + (γ.p x + δ * s) ^ 2) ^ ((3 * m + 1) / 2) := by
        refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        linarith
      have h3 : δ * ω * c ^ 2 - Q ≤ |γ.q x + δ * ω * c| := by
        have h4 : |δ * ω * c| - |γ.q x| ≤ |γ.q x + δ * ω * c| := by
          have := abs_sub_abs_le_abs_sub (δ * ω * c) (-γ.q x)
          rwa [abs_neg, sub_neg_eq_add, add_comm (δ * ω * c)] at this
        have h5 : |δ * ω * c| = δ * ω * |c| := by rw [abs_mul, abs_of_pos (by positivity)]
        have h6 : c ^ 2 ≤ |c| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg c]
        have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ δ * ω)
        linarith [hQ x hx]
      have h8 (t : ℝ) (ht : 0 ≤ t) : t - 1 ≤ t ^ (-m) := by
        rcases le_total t 1 with h | h
        · linarith [rpow_nonneg ht (-m)]
        · have := rpow_le_rpow_of_exponent_le h (by linarith : 1 ≤ -m)
          rw [rpow_one] at this
          linarith
      have h9 := h8 _ (abs_nonneg (γ.q x + δ * ω * c))
      have h10 : 0 ≤ |γ.q x + δ * ω * c| ^ (-m) := by positivity
      calc w * (δ * ω * c ^ 2 - (Q + 1)) ≤ w * |γ.q x + δ * ω * c| ^ (-m) :=
            mul_le_mul_of_nonneg_left (by linarith) hw0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h10
    have hc1 : IntervalIntegrable (fun x ↦ δ * ω * cos (ω * (x - a)) ^ 2) volume a b :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on hab.le
      ((hc1.sub (intervalIntegrable_const (c := Q + 1))).const_mul w)
      ((γ.wave δ ω hω0.ne').integrable hab.le (by linarith : m < 0)) hle
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hc1
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_cos_wave hab k,
      intervalIntegral.integral_const, smul_eq_mul] at h
    refine lt_of_lt_of_le ?_ h
    linarith


/-- For `−1/2 < m < 0` the integral is without bound too, among the curves with the same ends and
end tangents. -/
theorem exists_energy_gt_of_neg (hab : a < b) {m : ℝ} (hm : -(1 / 2) < m) (hm0 : m < 0)
    (γ : Curve a b) (M : ℝ) : ∃ γ' : Curve a b, SameEnds γ γ' ∧ M < energy m γ' := by
  obtain ⟨P, hP0, hP⟩ := exists_bound γ.continuousOn_slope
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound γ.cq
  set ω := frequency a b 0 with hω
  have hω0 : 0 < ω := frequency_pos hab 0
  have hωL : ω * (b - a) = 2 * π := by simpa using frequency_end hab 0
  set u := a + π / 6 / ω with hu
  set v := a + π / 3 / ω with hv
  have hπ := pi_pos
  have huv : u < v := by
    rw [hu, hv, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hω0]
    linarith
  have hau : a ≤ u := by rw [hu]; linarith [(by positivity : 0 < π / 6 / ω)]
  have hvb : v ≤ b := by
    have h1 : π / 3 / ω ≤ b - a := by
      rw [div_le_iff₀ hω0, mul_comm, hωL]
      linarith
    linarith
  set e := 3 * m + 1 with he
  set C := min ((1 / 4 : ℝ) ^ e) (3 ^ e) * (ω / 4) ^ (-m) * (v - u) with hC
  have hC0 : 0 < C := by
    have h1 : 0 < min ((1 / 4 : ℝ) ^ e) (3 ^ e) := lt_min (by positivity) (by positivity)
    have h2 := sub_pos.2 huv
    positivity
  have ht : Filter.Tendsto (fun K : ℝ ↦ C * K ^ (2 * m + 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).const_mul_atTop hC0
  obtain ⟨K, hK, hK1, hK2, hK3⟩ := ((ht.eventually_gt_atTop M).and
    ((Filter.eventually_ge_atTop (1 : ℝ)).and ((Filter.eventually_ge_atTop (4 * P)).and
      (Filter.eventually_ge_atTop (4 * Q / ω))))).exists
  have hK0 : 0 < K := by linarith
  refine ⟨γ.wave K ω hω0.ne', wave_ends hab γ K 0, hK.trans_le ?_⟩
  set γ' := γ.wave K ω hω0.ne' with hγ'
  have hi := γ'.integrable hab.le hm0
  have hle : ∀ x ∈ Icc u v, min ((1 / 4 : ℝ) ^ e) (3 ^ e) * (ω / 4) ^ (-m) * K ^ (2 * m + 1) ≤
      density m (γ'.p x) (γ'.q x) := by
    intro x hx
    have hxab : x ∈ Icc a b := ⟨hau.trans hx.1, hx.2.trans hvb⟩
    have a1 : π / 6 ≤ ω * (x - a) := by
      have : π / 6 / ω ≤ x - a := by linarith [hx.1]
      rwa [div_le_iff₀ hω0, mul_comm] at this
    have a2 : ω * (x - a) ≤ π / 3 := by
      have : x - a ≤ π / 3 / ω := by linarith [hx.2]
      rwa [le_div_iff₀ hω0, mul_comm] at this
    have hs : 1 / 2 ≤ sin (ω * (x - a)) := by
      rw [← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1
    have hc : 1 / 2 ≤ cos (ω * (x - a)) := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) a2
    have hs1 := sin_le_one (ω * (x - a))
    simp only [hγ', Curve.wave, density]
    set s := sin (ω * (x - a))
    set co := cos (ω * (x - a))
    have p1 := abs_le.1 (hP x hxab)
    have q1 := abs_le.1 (hQ x hxab)
    have b1 : K / 4 ≤ γ.p x + K * s := by nlinarith
    have b2 : γ.p x + K * s ≤ 2 * K := by nlinarith
    have b3 : K * (ω / 4) ≤ |γ.q x + K * ω * co| := by
      refine le_trans ?_ (le_abs_self _)
      have h1 : 4 * Q ≤ K * ω := by rwa [div_le_iff₀ hω0] at hK3
      have h2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K * ω)
      linarith
    set T := √(1 + (γ.p x + K * s) ^ 2) with hT
    have hT0 : 0 < T := by positivity
    have c1 : K / 4 ≤ T := le_sqrt_of_sq_le (by nlinarith)
    have c2 : T ≤ 3 * K := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hTe : (1 + (γ.p x + K * s) ^ 2) ^ (e / 2) = T ^ e := by
      rw [hT, sqrt_eq_rpow, ← rpow_mul (by positivity)]
      ring_nf
    have d1 : min ((1 / 4 : ℝ) ^ e) (3 ^ e) * K ^ e ≤ T ^ e := by
      rcases le_total 0 e with h | h
      · calc _ ≤ (1 / 4 : ℝ) ^ e * K ^ e :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (1 / 4 * K) ^ e := (mul_rpow (by norm_num) hK0.le).symm
          _ ≤ T ^ e := rpow_le_rpow (by positivity) (by linarith) h
      · calc _ ≤ (3 : ℝ) ^ e * K ^ e :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (3 * K) ^ e := (mul_rpow (by norm_num) hK0.le).symm
          _ ≤ T ^ e := rpow_le_rpow_of_nonpos hT0 c2 h
    have d2 : K ^ (-m) * (ω / 4) ^ (-m) ≤ |γ.q x + K * ω * co| ^ (-m) := by
      rw [← mul_rpow hK0.le (by positivity)]
      exact rpow_le_rpow (by positivity) b3 (by linarith)
    have d3 : K ^ (2 * m + 1) = K ^ e * K ^ (-m) := by
      rw [← rpow_add hK0, he]
      ring_nf
    rw [hTe, d3]
    calc _ = min ((1 / 4 : ℝ) ^ e) (3 ^ e) * K ^ e * (K ^ (-m) * (ω / 4) ^ (-m)) := by ring
      _ ≤ _ := mul_le_mul d1 d2 (by positivity) (by positivity)
  have h1 := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
    (hi.mono_set (by rw [uIcc_of_le huv.le, uIcc_of_le hab.le]; exact Icc_subset_Icc hau hvb)) hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := intervalIntegral.integral_mono_interval hau huv.le hvb
    (Filter.Eventually.of_forall fun x ↦ density_nonneg m (γ'.p x) (γ'.q x)) hi
  calc C * K ^ (2 * m + 1) = (v - u) * (min ((1 / 4 : ℝ) ^ e) (3 ^ e) * (ω / 4) ^ (-m) *
        K ^ (2 * m + 1)) := by rw [hC]; ring
    _ ≤ _ := h1.trans h2

end CurvaturePower
