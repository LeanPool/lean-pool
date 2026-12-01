/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitFaithfulExactLower

/-! The literal qubit fixed-angle rate allocation, with arbitrary comparison
weights below the two geometric capacities.  This is the scalar step used after
the actual complex rank-one directions have been extracted. -/

@[expose] public section


noncomputable section

namespace C149.GeneralQubitRateLP
open C149.DRE44.QubitFaithfulExactLower

/-- The two-cut expression is controlled by the three source affine caps.
The two comparison masses may be strictly smaller than their capacities. -/
theorem two_cut_three_caps (a b alpha beta z cap m0 m1 g0 g1 : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 ≤ alpha) (hαβ : alpha ≤ beta)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm : m0 + m1 ≤ z)
    (hcap : m0 ≤ cap) (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1)
    (hg0cap : g0 ≤ beta) (hg1cap : g1 ≤ alpha) :
    let X := g0*m0+g1*m1
    let Y := b*(min g0 g1)*(m0+m1)+
      a*((g0-min g0 g1)*m0+(g1-min g0 g1)*m1)
    Y ≤ b*X ∧ Y ≤ a*X+(b-a)*alpha*z ∧
      Y ≤ b*alpha*z+a*(beta-alpha)*cap := by
  dsimp only
  have hb : 0 ≤ b := ha.trans hab
  have hd : 0 ≤ b-a := sub_nonneg.mpr hab
  have hαz : 0 ≤ z := (add_nonneg hm0 hm1).trans hm
  have hcap0 : 0 ≤ cap := hm0.trans hcap
  have hmin0 : 0 ≤ min g0 g1 := le_min hg0 hg1
  have hminα : min g0 g1 ≤ alpha := (min_le_right _ _).trans hg1cap
  have hsum : min g0 g1*(m0+m1) ≤ alpha*z :=
    (mul_le_mul_of_nonneg_right hminα (add_nonneg hm0 hm1)).trans
      (mul_le_mul_of_nonneg_left hm hα)
  have hxm : min g0 g1*(m0+m1) ≤ g0*m0+g1*m1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left g0 g1)) hm0,
      mul_nonneg (sub_nonneg.mpr (min_le_right g0 g1)) hm1]
  have hfirst :
      b*min g0 g1*(m0+m1)+a*((g0-min g0 g1)*m0+(g1-min g0 g1)*m1) ≤
        b*(g0*m0+g1*m1) := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hxm)]
  have hsecond :
      b*min g0 g1*(m0+m1)+a*((g0-min g0 g1)*m0+(g1-min g0 g1)*m1) ≤
        a*(g0*m0+g1*m1)+(b-a)*alpha*z := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hsum)]
  refine ⟨hfirst,hsecond,?_⟩
  by_cases horder : g1 ≤ g0
  · rw [min_eq_right horder]
    have hxcap : g0*m0+g1*m1 ≤ alpha*z+(beta-alpha)*cap := by
      calc
        _ ≤ beta*m0+alpha*m1 := add_le_add
          (mul_le_mul_of_nonneg_right hg0cap hm0)
          (mul_le_mul_of_nonneg_right hg1cap hm1)
        _ = alpha*(m0+m1)+(beta-alpha)*m0 := by ring
        _ ≤ alpha*z+(beta-alpha)*cap := add_le_add
          (mul_le_mul_of_nonneg_left hm hα)
          (mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hαβ))
    have hminsum : g1*(m0+m1) ≤ alpha*z := by simpa [min_eq_right horder] using hsum
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hxcap),
      mul_nonneg hd (sub_nonneg.mpr hminsum)]
  · have hrev : g0 ≤ g1 := le_of_not_ge horder
    rw [min_eq_left hrev]
    have hxcap : g0*m0+g1*m1 ≤ alpha*z :=
      (add_le_add (mul_le_mul_of_nonneg_right (hrev.trans hg1cap) hm0)
        (mul_le_mul_of_nonneg_right hg1cap hm1)).trans
          (by nlinarith [mul_nonneg hα (sub_nonneg.mpr hm)])
    have hupper : b*(g0*m0+g1*m1) ≤ b*alpha*z :=
      by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hxcap hb
    have hextra : 0 ≤ a*(beta-alpha)*cap :=
      mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hαβ)) hcap0
    rw [min_eq_left hrev] at hfirst
    linarith

/-- Three affine inequalities are exactly the literal capped two-piece
fixed-angle source curve, including equal noise exponents. -/
theorem le_capped_value (a b alpha beta z cap x y : ℝ)
    (_ha : 0 ≤ a) (_hab : a ≤ b) (hαβ : alpha ≤ beta) (hcap : 0 ≤ cap)
    (h0 : y ≤ b * x) (h1 : y ≤ a * x + (b - a) * alpha * z)
    (h2 : y ≤ b * alpha * z + a * (beta - alpha) * cap) :
    y ≤ b*min x (alpha*z)+
      a*min (max (x-alpha*z) 0) ((beta-alpha)*cap) := by
  have hcapacity : 0 ≤ (beta-alpha)*cap := mul_nonneg (sub_nonneg.mpr hαβ) hcap
  by_cases hx : x ≤ alpha*z
  · rw [min_eq_left hx,max_eq_right (sub_nonpos.mpr hx),min_eq_left hcapacity]
    simpa using h0
  · have hx' : 0 ≤ x-alpha*z := sub_nonneg.mpr (le_of_not_ge hx)
    rw [min_eq_right (le_of_not_ge hx),max_eq_left hx']
    by_cases htail : x-alpha*z ≤ (beta-alpha)*cap
    · rw [min_eq_left htail]
      nlinarith [h1]
    · rw [min_eq_right (le_of_not_ge htail)]
      simpa only [mul_assoc] using h2

/-- Arbitrary capped rates and comparison weights below the actual capacities
are bounded by the source G_z at their actual input mass. -/
theorem two_cut_le_capped_value (a b alpha beta z cap m0 m1 g0 g1 : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 ≤ alpha) (hαβ : alpha ≤ beta)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm : m0 + m1 ≤ z)
    (hcap : m0 ≤ cap) (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1)
    (hg0cap : g0 ≤ beta) (hg1cap : g1 ≤ alpha) :
    b*(min g0 g1)*(m0+m1)+
      a*((g0-min g0 g1)*m0+(g1-min g0 g1)*m1) ≤
      b*min (g0*m0+g1*m1) (alpha*z)+
        a*min (max (g0*m0+g1*m1-alpha*z) 0) ((beta-alpha)*cap) := by
  obtain ⟨h0,h1,h2⟩ := two_cut_three_caps a b alpha beta z cap m0 m1 g0 g1
    ha hab hα hαβ hm0 hm1 hm hcap hg0 hg1 hg0cap hg1cap
  exact le_capped_value a b alpha beta z cap _ _ ha hab hαβ (hm0.trans hcap) h0 h1 h2

end C149.GeneralQubitRateLP
