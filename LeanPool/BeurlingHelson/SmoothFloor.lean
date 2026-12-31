/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.WeightedRpow

/-! # Smooth regularization of unit-interval values -/

@[expose] public section
namespace FourierBank

namespace FourierSmoothFloor
open FourierWeightedResidual

/-- The regularization `(x + δ) / (1 + δ)`. -/
noncomputable def regularize (δ x : ℝ) : ℝ := (x+δ)/(1+δ)

theorem reg_pos (δ x : ℝ) (hd : 0 < δ) (hx : 0 ≤ x) : 0<regularize δ x := by
  unfold regularize
  positivity

theorem reg_le_one (δ x : ℝ) (hd : 0 < δ) (hx : x ≤ 1) : regularize δ x≤1 := by
  unfold regularize
  apply (div_le_one (by positivity : 0<1+δ)).mpr
  linarith

theorem le_reg (δ x : ℝ) (hd : 0 < δ) (hx : x ≤ 1) : x≤regularize δ x := by
  unfold regularize
  apply (le_div_iff₀ (by positivity : 0<1+δ)).mpr
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hx)]

theorem reg_product_identity (δ x y : ℝ) (hd : 0 < δ) :
    regularize δ x * regularize δ y - regularize δ (x*y) =
      -δ*(1-x)*(1-y)/(1+δ)^2 := by
  unfold regularize
  have h : 1+δ ≠ 0 := by positivity
  field_simp
  ring

theorem reg_product_error (δ x y : ℝ) (hd : 0 < δ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |regularize δ x * regularize δ y - regularize δ (x*y)|≤δ := by
  rw [reg_product_identity δ x y hd]
  have hxy : 0≤(1-x)*(1-y) := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)
  have hn : -δ*(1-x)*(1-y)/(1+δ)^2≤0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonneg hd.le hxy]
  rw [abs_of_nonpos hn, ← neg_div]
  apply (div_le_iff₀ (by positivity : 0<(1+δ)^2)).mpr
  have hprod : (1-x)*(1-y)≤1 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1-x≤1 by linarith) (sub_nonneg.mpr hy1)]
  have h1 := mul_le_mul_of_nonneg_left hprod hd.le
  have h2 : δ≤δ*(1+δ)^2 := by
    apply (le_mul_iff_one_le_right hd).mpr
    nlinarith
  nlinarith

theorem reg_sqrt_ordered (δ x y : ℝ) (hd : 0 < δ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.sqrt (regularize δ y)-Real.sqrt (regularize δ x) ≤ Real.sqrt y-Real.sqrt x := by
  have hy0 := hx.trans hxy
  have hmono : regularize δ x≤regularize δ y := by
    unfold regularize
    gcongr
  have ha := Real.sqrt_le_sqrt hmono
  have hb := Real.sqrt_le_sqrt hxy
  have hxreg := Real.sqrt_le_sqrt (le_reg δ x hd (hxy.trans hy))
  have hyreg := Real.sqrt_le_sqrt (le_reg δ y hd hy)
  have hden : 0<Real.sqrt (regularize δ y)+Real.sqrt (regularize δ x) :=
    add_pos (Real.sqrt_pos.mpr (reg_pos δ y hd hy0)) (Real.sqrt_pos.mpr (reg_pos δ x hd hx))
  have hsum : Real.sqrt y+Real.sqrt x ≤ Real.sqrt (regularize δ y)+Real.sqrt (regularize δ x) := by
      linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hb)
  have hleft : (Real.sqrt (regularize δ y)-Real.sqrt (regularize δ x)) *
      (Real.sqrt (regularize δ y)+Real.sqrt (regularize δ x)) = regularize δ y-regularize δ x := by
    nlinarith [Real.sq_sqrt (reg_pos δ y hd hy0).le,Real.sq_sqrt (reg_pos δ x hd hx).le]
  have hright : (Real.sqrt y-Real.sqrt x)*(Real.sqrt y+Real.sqrt x)=y-x := by
    nlinarith [Real.sq_sqrt hy0,Real.sq_sqrt hx]
  have hdiff : regularize δ y-regularize δ x≤y-x := by
    unfold regularize
    rw [←sub_div]
    simp only [add_sub_add_right_eq_sub]
    apply (div_le_iff₀ (by positivity : 0<1+δ)).mpr
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hxy)]
  apply (mul_le_mul_iff_right₀ hden).mp
  rw [hright] at hmul
  nlinarith [hdiff,hmul,hleft]

theorem reg_sqrt_contraction (δ x y : ℝ) (hd : 0 < δ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |Real.sqrt (regularize δ x)-Real.sqrt (regularize δ y)|≤|Real.sqrt x-Real.sqrt y| := by
  rcases le_total x y with h | h
  · have hmono : regularize δ x≤regularize δ y := by unfold regularize; gcongr
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hmono)),neg_sub,
      abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt h)),neg_sub]
    exact reg_sqrt_ordered δ x y hd hx h hy1
  · have hmono : regularize δ y≤regularize δ x := by unfold regularize; gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hmono)),
      abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    exact reg_sqrt_ordered δ y x hd hy h hx1

theorem root_weighted_power (x y t : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt x*|x^t-y^t|≤2*|Real.sqrt x-Real.sqrt y| := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  have ha : 0<a := Real.sqrt_pos.mpr hx
  have hb : 0<b := Real.sqrt_pos.mpr hy
  have ha1 : a≤1 := by dsimp [a]; simpa using Real.sqrt_le_sqrt hx1
  have hb1 : b≤1 := by dsimp [b]; simpa using Real.sqrt_le_sqrt hy1
  have hz : 0<min a b := lt_min ha hb
  have hz1 : min a b≤1 := (min_le_left _ _).trans ha1
  have h := weighted_power_floor a b (min a b) (2*t) ha.le ha1 hb.le hb1 hz hz1 (by linarith)
      (by linarith)
  rw [max_eq_left (min_le_left _ _),max_eq_left (min_le_right _ _)] at h
  dsimp [a,b] at h
  rw [sqrt_rpow_double _ _ hx.le,sqrt_rpow_double _ _ hy.le] at h
  exact h

theorem smooth_self_residual (δ x y v t : ℝ) (hd : 0 < δ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (x*y)*|regularize δ x^t*regularize δ y^t-regularize δ v^t|
      ≤ 2*Real.sqrt δ + 2*|Real.sqrt (x*y)-Real.sqrt v| := by
  let X := x*y
  let A := regularize δ x*regularize δ y
  let B := regularize δ X
  let C := regularize δ v
  have hX : 0≤X := mul_nonneg hx hy
  have hX1 : X≤1 := by dsimp [X]; nlinarith [mul_le_mul_of_nonneg_right hx1 hy]
  have hA : 0<A := mul_pos (reg_pos δ x hd hx) (reg_pos δ y hd hy)
  have hA1 : A≤1 := by
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_right (reg_le_one δ x hd hx1) (reg_pos δ y hd hy).le,reg_le_one
        δ y hd hy1]
  have hB : 0<B := reg_pos δ X hd hX
  have hB1 : B≤1 := reg_le_one δ X hd hX1
  have hC : 0<C := reg_pos δ v hd hv
  have hC1 : C≤1 := reg_le_one δ v hd hv1
  have hXA : X≤A := mul_le_mul (le_reg δ x hd hx1) (le_reg δ y hd hy1) hy (reg_pos δ x hd hx).le
  have hXB : X≤B := le_reg δ X hd hX1
  have h1 := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hXA) (abs_nonneg (A^t-B^t))).trans
    (root_weighted_power A B t hA hA1 hB hB1 ht ht1)
  have h2 := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hXB) (abs_nonneg (B^t-C^t))).trans
    (root_weighted_power B C t hB hB1 hC hC1 ht ht1)
  have he := (sqrt_difference_bound A B hA.le hB.le).trans
      (Real.sqrt_le_sqrt (reg_product_error δ x y hd hx hx1 hy hy1))
  have hc := reg_sqrt_contraction δ X v hd hX hX1 hv hv1
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le (A^t) (B^t) (C^t)) (Real.sqrt_nonneg X)
  have hfinal : Real.sqrt X*|A^t-C^t|≤2*Real.sqrt δ+2*|Real.sqrt X-Real.sqrt v| := by
    change |Real.sqrt B-Real.sqrt C|≤|Real.sqrt X-Real.sqrt v| at hc
    dsimp only [A,B] at he
    change |Real.sqrt A-Real.sqrt B|≤Real.sqrt δ at he
    nlinarith [htri,h1,h2,he,hc]
  rw [←Real.mul_rpow (reg_pos δ x hd hx).le (reg_pos δ y hd hy).le]
  exact hfinal

end FourierSmoothFloor

end FourierBank
