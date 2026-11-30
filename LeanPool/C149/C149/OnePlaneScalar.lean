/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ActualPlaneRankTransport

/-!
Scalar mass and angle functions for the one-plane model, with positivity on their physical
domain.
-/

@[expose] public section


noncomputable section

namespace C149.OnePlaneScalar

/-- Scalar weight of the label-zero direction. -/
def hZero (p q t : ℝ) : ℝ := p*t+q*(1-t)
/-- Scalar weight of the label-one direction. -/
def hOne (p q t : ℝ) : ℝ := p*(1-t)+q*t
/-- Label-zero mass after the one-plane normalization. -/
def kMass (p q t : ℝ) : ℝ := p*q/hZero p q t
/-- Label-one mass after the one-plane normalization. -/
def lMass (p q t : ℝ) : ℝ := p*q/hOne p q t
/-- Total normalized mass as a function of the plane angle. -/
def zAngle (p q t : ℝ) : ℝ := kMass p q t+lMass p q t
/-- Larger root of the scalar two-weight mass expression. -/
def mPlus (p q z : ℝ) : ℝ := (z+Real.sqrt (z*(z-4*p*q)))/2

theorem hZero_pos (p q t : ℝ) (_hp : 0 < p) (hq : 0 < q)
    (hpq : q ≤ p) (ht0 : 0 ≤ t) : 0<hZero p q t := by
  have hm : 0≤(p-q)*t := mul_nonneg (sub_nonneg.mpr hpq) ht0
  dsimp [hZero]
  nlinarith

theorem hOne_pos (p q t : ℝ) (_hp : 0 < p) (hq : 0 < q)
    (hpq : q ≤ p) (ht1 : t ≤ 1) : 0<hOne p q t := by
  have hm : 0≤(p-q)*(1-t) :=
    mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr ht1)
  dsimp [hOne]
  nlinarith

theorem hZero_add_hOne (p q t : ℝ) (hpq : p + q = 1) :
    hZero p q t+hOne p q t=1 := by
  dsimp [hZero,hOne]
  nlinarith

theorem hZero_mul_hOne (p q t : ℝ) :
    hZero p q t*hOne p q t=p*q+(p-q)^2*t*(1-t) := by
  dsimp [hZero,hOne]
  ring

theorem zAngle_formula (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : q ≤ p) (hpq1 : p + q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    zAngle p q t=p*q/(hZero p q t*hOne p q t) := by
  have h0 := (hZero_pos p q t hp hq hpq ht0).ne'
  have h1 := (hOne_pos p q t hp hq hpq ht1).ne'
  have hsum := hZero_add_hOne p q t hpq1
  dsimp [zAngle,kMass,lMass]
  field_simp
  nlinarith

theorem masses_product (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : q ≤ p) (hpq1 : p + q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    kMass p q t*lMass p q t=p*q*zAngle p q t := by
  rw [zAngle_formula p q t hp hq hpq hpq1 ht0 ht1]
  dsimp [kMass,lMass]
  ring

theorem zAngle_bounds (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : q ≤ p) (hpq1 : p + q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    4*p*q≤zAngle p q t ∧ zAngle p q t≤1 := by
  let h0 := hZero p q t
  let h1 := hOne p q t
  have h0pos : 0<h0 := hZero_pos p q t hp hq hpq ht0
  have h1pos : 0<h1 := hOne_pos p q t hp hq hpq ht1
  have hd : 0<h0*h1 := mul_pos h0pos h1pos
  have hsum : h0+h1=1 := hZero_add_hOne p q t hpq1
  have hprod : h0*h1=p*q+(p-q)^2*t*(1-t) := hZero_mul_hOne p q t
  have hsq : 0≤(p-q)^2 := sq_nonneg _
  have htt : 0≤t*(1-t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have hterm : 0≤(p-q)^2*(t*(1-t)) := mul_nonneg hsq htt
  have hupper : h0*h1≤1/4 := by nlinarith [sq_nonneg (h0-h1)]
  have hlower : p*q≤h0*h1 := by nlinarith
  rw [zAngle_formula p q t hp hq hpq hpq1 ht0 ht1]
  constructor
  · apply (le_div_iff₀ hd).mpr
    have hpqpos : 0<p*q := mul_pos hp hq
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    simpa using hlower

theorem mPlus_eq_max_masses (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : q ≤ p) (hpq1 : p + q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mPlus p q (zAngle p q t)=max (kMass p q t) (lMass p q t) := by
  let k := kMass p q t
  let l := lMass p q t
  let z := zAngle p q t
  have hz : z=k+l := rfl
  have hkl : k*l=p*q*z := masses_product p q t hp hq hpq hpq1 ht0 ht1
  have hdisc : z*(z-4*p*q)=(k-l)^2 := by
    rw [hz] at hkl ⊢
    nlinarith [hkl]
  rcases le_total k l with hkle | hlke
  · have habs : |k-l|=l-k := by
      simpa only [neg_sub] using abs_of_nonpos (sub_nonpos.mpr hkle)
    rw [show mPlus p q z=(z+Real.sqrt (z*(z-4*p*q)))/2 from rfl,
      hdisc, Real.sqrt_sq_eq_abs, habs]
    rw [max_eq_right hkle]
    linarith
  · have habs : |k-l|=k-l := abs_of_nonneg (sub_nonneg.mpr hlke)
    rw [show mPlus p q z=(z+Real.sqrt (z*(z-4*p*q)))/2 from rfl,
      hdisc, Real.sqrt_sq_eq_abs, habs]
    rw [max_eq_left hlke]
    linarith

end C149.OnePlaneScalar
