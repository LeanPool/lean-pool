/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Log Perturbation Estimate -/

@[expose] public section

namespace Hilbert16

/-- Quantitative first-order logarithmic perturbation estimate.
Source: the logarithmic expansion in §3.3, lines 350–353 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
Write u=-p/h+r. The hypotheses give |u|,|u'|≤(P+E)/h≤1/2 and |v|≤1/2.
The Taylor bound gives |log(1+u)-u|≤2u² and |log(1+v)|≤2|v|.
Thus q-p=-h*r-h*(log(1+u)-u)-log(1+v) has the asserted bound.
Differentiation gives q'-p'=-h*r'+h*u*u'/(1+u)-v'/(1+v);
both denominators are at least 1/2, giving the same bound for the derivative. -/
theorem log_perturbation_estimate
    (p r v : ℝ → ℝ) (z p' r' v' h P E V : ℝ)
    (hp : HasDerivAt p p' z) (hr : HasDerivAt r r' z) (hv : HasDerivAt v v' z)
    (hh : 1 ≤ h) (hP : 0 ≤ P) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hU : 2 * (P + E) ≤ h) (hVh : 2 * V ≤ h)
    (hp0 : |p z| ≤ P) (hp1 : |p'| ≤ P)
    (hr0 : |r z| ≤ E / h ^ 2) (hr1 : |r'| ≤ E / h ^ 2)
    (hv0 : |v z| ≤ V / h) (hv1 : |v'| ≤ V / h) :
    let q := fun x ↦ -h * Real.log (1 + (-p x / h + r x)) - Real.log (1 + v x)
    |q z - p z| ≤ (E + 2 * (P + E)^2 + 2 * V) / h ∧
    |deriv q z - p'| ≤ (E + 2 * (P + E)^2 + 2 * V) / h := by
  have hhpos : 0 < h := by linarith
  have hhne := hhpos.ne'
  let U := P + E
  have hUn : 0 ≤ U := add_nonneg hP hE
  let u := fun x ↦ -p x / h + r x
  let u' := -p' / h + r'
  have hu : HasDerivAt u u' z := (hp.neg.div_const h).add hr
  have hsmall (x y : ℝ) (hx : |x| ≤ P) (hy : |y| ≤ E / h^2) :
      |-x / h + y| ≤ U / h := by
    calc
      _ ≤ |-x / h| + |y| := abs_add_le _ _
      _ ≤ P / h + E / h^2 := by
        rw [abs_div, abs_neg, abs_of_pos hhpos]
        exact add_le_add (div_le_div_of_nonneg_right hx hhpos.le) hy
      _ ≤ U / h := by
        dsimp [U]; rw [add_div]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hE hhpos (by nlinarith : h ≤ h^2))
  have hu0 : |u z| ≤ U / h := hsmall _ _ hp0 hr0
  have hu1 : |u'| ≤ U / h := hsmall _ _ hp1 hr1
  have huhalf : |u z| ≤ 1/2 := hu0.trans ((div_le_iff₀ hhpos).mpr (by dsimp [U]; linarith))
  have hvhalf : |v z| ≤ 1/2 := hv0.trans ((div_le_iff₀ hhpos).mpr (by linarith))
  have hub : 1/2 ≤ 1 + u z := by linarith [(abs_le.mp huhalf).1]
  have hvb : 1/2 ≤ 1 + v z := by linarith [(abs_le.mp hvhalf).1]
  have hup : 0 < 1 + u z := by linarith
  have hvp : 0 < 1 + v z := by linarith
  have hlog (t : ℝ) (ht : |t| ≤ 1/2) :
      |Real.log (1+t)| ≤ 2*|t| ∧ |Real.log (1+t)-t| ≤ 2*|t|^2 := by
    have ht1 : |-t| < 1 := by rw [abs_neg]; linarith
    have hden : 0 < 1 - |t| := by linarith
    have hzero := Real.abs_log_sub_add_sum_range_le ht1 0
    have hone := Real.abs_log_sub_add_sum_range_le ht1 1
    simp only [Finset.sum_range_zero, zero_add, pow_one, abs_neg, sub_neg_eq_add] at hzero
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
      abs_neg, sub_neg_eq_add] at hone
    constructor
    · exact hzero.trans ((div_le_iff₀ hden).mpr (by nlinarith [abs_nonneg t]))
    · have he : |-t + Real.log (1+t)| = |Real.log (1+t)-t| := by congr 1; ring
      rw [he] at hone
      norm_num only at hone
      have hmargin : 0 ≤ 1 / 2 - |t| := by linarith
      have hmul := mul_nonneg (sq_nonneg |t|) hmargin
      exact hone.trans ((div_le_iff₀ hden).mpr (by nlinarith))
  have hell : |Real.log (1+u z)-u z| ≤ 2*(U/h)^2 :=
    (hlog _ huhalf).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hu0 2) (by norm_num))
  have hlv : |Real.log (1+v z)| ≤ 2*V/h :=
    (hlog _ hvhalf).1.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hv0 (by norm_num))
  have hprod : |u z * u'| ≤ (U/h)^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hu0 hu1 (abs_nonneg _) (div_nonneg hUn hhpos.le)
  have hfrac : |u z * u' / (1+u z)| ≤ 2*(U/h)^2 := by
    rw [abs_div, abs_of_pos hup]
    apply (div_le_iff₀ hup).mpr
    exact hprod.trans (by nlinarith [sq_nonneg (U/h)])
  have hvfrac : |v' / (1+v z)| ≤ 2*V/h := by
    rw [abs_div, abs_of_pos hvp]
    apply (div_le_iff₀ hvp).mpr
    rw [mul_div_assoc]
    exact hv1.trans (by nlinarith [div_nonneg hV hhpos.le])
  have hsum : h*(E/h^2) + h*(2*(U/h)^2) + 2*V/h =
      (E+2*(P+E)^2+2*V)/h := by dsimp [U]; field_simp
  constructor
  · have hid : -h * Real.log (1 + (-p z / h + r z)) - Real.log (1 + v z) - p z =
        -h*r z - h*(Real.log (1+u z)-u z) - Real.log (1+v z) := by
      dsimp [u]
      field_simp [hhne]
      ring
    rw [hid]
    calc
      _ ≤ |-h*r z| + |h*(Real.log (1+u z)-u z)| + |Real.log (1+v z)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ h*(E/h^2) + h*(2*(U/h)^2) + 2*V/h := by
        simp only [abs_mul, abs_neg, abs_of_pos hhpos]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr0 hhpos.le)
          (mul_le_mul_of_nonneg_left hell hhpos.le)) hlv
      _ = _ := hsum
  · have hq := (((hu.const_add 1).log hup.ne').const_mul (-h)).sub
      ((hv.const_add 1).log hvp.ne')
    rw [show deriv (fun x ↦ -h * Real.log (1 + (-p x / h + r x)) -
        Real.log (1+v x)) z = -h*(u'/(1+u z))-v'/(1+v z) from hq.deriv]
    have hid : -h*(u'/(1+u z))-v'/(1+v z)-p' =
        -h*r' + h*(u z*u'/(1+u z)) - v'/(1+v z) := by
      dsimp [u']
      field_simp [hhne, hup.ne']
      ring
    rw [hid]
    calc
      _ ≤ |-h*r'| + |h*(u z*u'/(1+u z))| + |v'/(1+v z)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ h*(E/h^2) + h*(2*(U/h)^2) + 2*V/h := by
        simp only [abs_mul, abs_neg, abs_of_pos hhpos]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr1 hhpos.le)
          (mul_le_mul_of_nonneg_left hfrac hhpos.le)) hvfrac
      _ = _ := hsum

end Hilbert16
