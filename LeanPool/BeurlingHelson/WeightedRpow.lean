/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Weighted real-power and square-root inequalities -/

@[expose] public section
namespace FourierBank

namespace FourierWeightedResidual

theorem weighted_power_ordered (a b s : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    b*(b^s-a^s) ≤ 2*(b-a) := by
  have hb0 : 0<b := ha.trans_le hab
  have hr0 : 0<a/b := div_pos ha hb0
  have hr1 : a/b≤1 := (div_le_one hb0).mpr hab
  have hp : (a/b)^2 ≤ (a/b)^s := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hs2
  have hp1 : (a/b)^s≤1 := Real.rpow_le_one hr0.le hr1 hs
  have he : a^s=(a/b)^s*b^s := by
    rw [Real.div_rpow ha.le hb0.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb0 s).ne']
  rw [he,show b^s-(a/b)^s*b^s=b^s*(1-(a/b)^s) by ring]
  have hbs : b^s≤1 := Real.rpow_le_one hb0.le hb hs
  have h0 : 0≤1-(a/b)^s := sub_nonneg.mpr hp1
  have h1 : b^s*(1-(a/b)^s)≤1-(a/b)^s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbs h0
  apply (mul_le_mul_of_nonneg_left h1 hb0.le).trans
  have hh : 1-(a/b)^s≤2*(1-a/b) := by nlinarith [sq_nonneg (1-a/b)]
  apply (mul_le_mul_of_nonneg_left hh hb0.le).trans
  have hbne : b≠0 := hb0.ne'
  apply le_of_eq
  field_simp

theorem weighted_power_floor (a b z s : ℝ) (_ha : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb : 0 ≤ b) (hb1 : b ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    a*|((max a z)^s)-((max b z)^s)|≤2*|a-b| := by
  let u := max a z
  let v := max b z
  have hu : 0<u := hz.trans_le (le_max_right _ _)
  have hv : 0<v := hz.trans_le (le_max_right _ _)
  have hu1 : u≤1 := max_le ha1 hz1
  have hv1 : v≤1 := max_le hb1 hz1
  have hau : a≤u := le_max_left _ _
  have hdist : |u-v|≤|a-b| := by
    rw [abs_sub_le_iff]
    constructor
    · apply (max_sub_max_le_max a z b z).trans
      rw [sub_self]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · apply (max_sub_max_le_max b z a z).trans
      rw [sub_self]
      exact max_le (by rw [← neg_sub]; exact neg_le_abs _) (abs_nonneg _)
  rcases le_total u v with h | h
  · have hp : u^s≤v^s := Real.rpow_le_rpow hu.le h hs
    change a*|u^s-v^s|≤2*|a-b|
    rw [abs_of_nonpos (sub_nonpos.mpr hp),neg_sub]
    apply (mul_le_mul_of_nonneg_right (hau.trans h) (sub_nonneg.mpr hp)).trans
    apply (weighted_power_ordered u v s hu h hv1 hs hs2).trans
    rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] at hdist
    linarith
  · have hp : v^s≤u^s := Real.rpow_le_rpow hv.le h hs
    change a*|u^s-v^s|≤2*|a-b|
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    apply (mul_le_mul_of_nonneg_right hau (sub_nonneg.mpr hp)).trans
    apply (weighted_power_ordered v u s hv h hu1 hs hs2).trans
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    linarith

/-- Uniform floor discrepancy with the self-weight. No inverse power of
the cutoff enters this estimate. Here a,b,c are the square roots of the
three original [0,1] inputs, and z is the square root of the cutoff. -/
theorem weighted_pair_residual (a b c z s : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    (a*b)*|((max a z*max b z)^s)-(max c (z*z))^s| ≤ 2*|a*b-c|+z := by
  have hab : 0≤a*b := mul_nonneg ha hb
  have hab1 : a*b≤1 := by nlinarith [mul_le_mul_of_nonneg_right ha1 hb]
  have hz20 : 0<z*z := mul_pos hz hz
  have hz21 : z*z≤1 := by nlinarith [mul_le_mul_of_nonneg_right hz1 hz.le]
  by_cases h : z≤a ∧ z≤b
  · rw [max_eq_left h.1,max_eq_left h.2]
    have hza : z*z≤a*b := mul_le_mul h.1 h.2 hz.le ha
    have hh := weighted_power_floor (a*b) c (z*z) s hab hab1 hc hc1 hz20 hz21 hs hs2
    rw [max_eq_left hza] at hh
    linarith
  · push Not at h
    have hsmall : a*b≤z := by
      by_cases ha' : z≤a
      · exact (mul_le_mul_of_nonneg_right ha1 hb).trans (by simpa using (h ha').le)
      · exact (mul_le_mul_of_nonneg_left hb1 ha).trans (by simpa using (lt_of_not_ge ha').le)
    have hP : 0≤max a z*max b z :=
        mul_nonneg (ha.trans (le_max_left _ _)) (show 0≤max b z from hb.trans (le_max_left b z))
    have hP1 : max a z*max b z≤1 := by
      have h1 : max a z≤1 := max_le ha1 hz1
      have h2 : max b z≤1 := max_le hb1 hz1
      nlinarith [mul_le_mul_of_nonneg_right h1 (show 0≤max b z from hb.trans (le_max_left b z))]
    have hQ : 0≤max c (z*z) := hc.trans (le_max_left _ _)
    have hQ1 : max c (z*z)≤1 := max_le hc1 hz21
    have hh : |(max a z*max b z)^s-(max c (z*z))^s|≤1 := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [Real.rpow_le_one hP hP1 hs,Real.rpow_nonneg hQ s]
      · linarith [Real.rpow_le_one hQ hQ1 hs,Real.rpow_nonneg hP s]
    have hmul := mul_le_mul_of_nonneg_left hh hab
    rw [mul_one] at hmul
    linarith [abs_nonneg (a*b-c)]

theorem sqrt_jensen_pair_gap (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b / 2) :
    b/25 ≤ Real.sqrt ((a^2+b^2)/2)-(a+b)/2 := by
  have hnon : 0≤(a+b)/2+b/25 := by positivity
  have hx : 0≤(a^2+b^2)/2 := by positivity
  have hs : (a-b/2)^2≥0 := sq_nonneg _
  have hprod := mul_nonneg (sub_nonneg.mpr h) hb
  have hprod2 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (show a≤b by linarith))
  have hquad : ((a+b)/2+b/25)^2≤(a^2+b^2)/2 := by
    nlinarith [hprod,hprod2,hs,sq_nonneg b]
  have hsqrt : (a+b)/2+b/25≤Real.sqrt ((a^2+b^2)/2) := by
    exact (Real.le_sqrt hnon hx).mpr hquad
  linarith

theorem sqrt_jensen_pair_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0≤Real.sqrt ((a^2+b^2)/2)-(a+b)/2 := by
  have hnon : 0≤(a+b)/2 := by positivity
  have hx : 0≤(a^2+b^2)/2 := by positivity
  have hsqrt : (a+b)/2≤Real.sqrt ((a^2+b^2)/2) :=
    (Real.le_sqrt hnon hx).mpr (by nlinarith [sq_nonneg (a-b)])
  linarith

theorem sqrt_difference_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x-Real.sqrt y|≤Real.sqrt |x-y| := by
  rcases le_total x y with h | h
  · have hs := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (sub_nonpos.mpr hs),neg_sub,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    apply (Real.le_sqrt (by linarith) (by linarith)).mpr
    have hprod := mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs)
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy]
  · have hs := Real.sqrt_le_sqrt h
    rw [abs_of_nonneg (sub_nonneg.mpr hs),abs_of_nonneg (sub_nonneg.mpr h)]
    apply (Real.le_sqrt (by linarith) (by linarith)).mpr
    have hprod := mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hs)
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy]

theorem sqrt_max (a b : ℝ) : Real.sqrt (max a b)=max (Real.sqrt a) (Real.sqrt b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (Real.sqrt_le_sqrt h)]
  · rw [max_eq_left h,max_eq_left (Real.sqrt_le_sqrt h)]

theorem sqrt_rpow_double (x t : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x)^(2*t)=x^t := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx]
  congr 1
  ring

theorem self_residual_original (x y v δ τ : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ τ) (ht1 : τ ≤ 1) :
    Real.sqrt (x*y)*|((max x δ)^τ)*((max y δ)^τ)-(max v (δ*δ))^τ|
      ≤ 2*Real.sqrt |x*y-v|+Real.sqrt δ := by
  have sq1 : ∀ a : ℝ, a≤1 → Real.sqrt a≤1 := by
    intro a ha
    simpa using Real.sqrt_le_sqrt ha
  have h := weighted_pair_residual (Real.sqrt x) (Real.sqrt y) (Real.sqrt v) (Real.sqrt δ) (2*τ)
    (Real.sqrt_nonneg _) (sq1 _ hx1) (Real.sqrt_nonneg _) (sq1 _ hy1)
    (Real.sqrt_nonneg _) (sq1 _ hv1) (Real.sqrt_pos.2 hδ) (sq1 _ hδ1)
    (by linarith) (by linarith)
  rw [←Real.sqrt_mul hx,←sqrt_max x δ,←sqrt_max y δ,←Real.sqrt_mul (hx.trans (le_max_left x δ)),
    ←Real.sqrt_mul hδ.le,←sqrt_max v (δ*δ),sqrt_rpow_double _ _
        (mul_nonneg (hx.trans (le_max_left x δ)) (hy.trans (le_max_left y δ))),
    sqrt_rpow_double _ _ (hv.trans (le_max_left v (δ*δ))),Real.mul_rpow
        (hx.trans (le_max_left x δ)) (hy.trans (le_max_left y δ))] at h
  have hh := sqrt_difference_bound (x*y) v (mul_nonneg hx hy) hv
  linarith

end FourierWeightedResidual

end FourierBank
