/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.AliasScalar
public import LeanPool.FixedTargetFourierLimits.LocalTargetLog
public import LeanPool.FixedTargetFourierLimits.QuotientSector
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative alias exclusion at the finite witness nodes of Appendix A.1. -/

@[expose] public section

namespace C153.QuantitativeAlias

open C153.FiniteSampleCH C153.LocalTargetLog

/-- The Appendix A.1 ratio bound, for both the near and far exponential roots. -/
theorem norm_sub_div_le (a k t : ℝ) (lam : ℂ)
    (ht : 1 ≤ t) (ha : -(1 / 2 : ℝ) ≤ a) (hk : |k| ≤ 1)
    (hsector : |lam.im| ≤ (t + 1) * (-lam.re))
    (hmargin : (t + 1) * (-a) + |k| ≤ 2) :
    let ell := (a : ℂ) + (k : ℂ) * Complex.I
    ‖ell - lam‖ / (1 + ‖lam - a‖) ≤
      16 * t * ‖Complex.exp ell - Complex.exp lam‖ := by
  intro ell
  let d := ‖Complex.exp ell - Complex.exp lam‖
  have ht_pos : 0 < t := by linarith
  have hd : 0 ≤ d := norm_nonneg _
  have hden : 0 < 1 + ‖lam - (a : ℂ)‖ := by positivity
  change ‖ell - lam‖ / (1 + ‖lam - (a : ℂ)‖) ≤ 16 * t * d
  by_cases hlarge : 1 ≤ 16 * t * d
  · have hrewrite : ell - lam = (k : ℂ) * Complex.I - (lam - a) := by
      dsimp [ell]
      ring
    rw [hrewrite]
    apply le_trans _ hlarge
    apply (div_le_iff₀ hden).mpr
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      (norm_sub_le ((k : ℂ) * Complex.I) (lam - a)).trans (by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add_left hk _)
  have ht_d : 16 * t * d < 1 := not_le.mp hlarge
  have hdlt : d < 1 / 16 := by nlinarith
  have hreal : ell.re = a := by simp [ell]
  have him : ell.im = k := by simp [ell, Complex.mul_im]
  have hnormExp : 1 / 2 ≤ ‖Complex.exp ell‖ := by
    rw [Complex.norm_exp, hreal]
    linarith [Real.add_one_le_exp a]
  let u := (Complex.exp lam - Complex.exp ell) / Complex.exp ell
  have hu_norm : ‖u‖ ≤ 2 * d := by
    dsimp only [u]
    rw [norm_div, norm_sub_rev (Complex.exp lam)]
    apply (div_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero ell))).mpr
    change d ≤ _
    nlinarith
  have hu_half : ‖u‖ ≤ 1 / 2 := by linarith
  let δ := Complex.log (1 + u)
  have hδ : ‖δ‖ ≤ 4 * d := by
    have := Complex.norm_log_one_add_half_le_self hu_half
    change ‖δ‖ ≤ (3 / 2) * ‖u‖ at this
    linarith
  have hrat : 1 + u = Complex.exp lam / Complex.exp ell := by
    dsimp [u]
    rw [sub_div, div_self (Complex.exp_ne_zero ell)]
    ring
  have hhexp : Complex.exp lam = Complex.exp (ell + δ) := by
    have hnonzero : 1 + u ≠ 0 := by
      rw [hrat]
      exact div_ne_zero (Complex.exp_ne_zero lam) (Complex.exp_ne_zero ell)
    rw [Complex.exp_add, Complex.exp_log hnonzero, hrat]
    field_simp
  have hδ_re : |δ.re| ≤ 4 * d := (Complex.abs_re_le_norm δ).trans hδ
  have hδ_im : |δ.im| ≤ 4 * d := (Complex.abs_im_le_norm δ).trans hδ
  have halias_margin : (t + 1) * (-(ell + δ).re) + |(ell + δ).im| < 2 * Real.pi := by
    rw [Complex.add_re, Complex.add_im, hreal, him]
    have hδ_le := (abs_le.mp hδ_re).1
    have hRe : (t + 1) * (-(a + δ.re)) ≤ (t + 1) * (-a + 4 * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hIm : |k + δ.im| ≤ |k| + 4 * d :=
      (abs_add_le k δ.im).trans (add_le_add_right hδ_im _)
    nlinarith [Real.two_le_pi]
  have hnoalias := C153.AliasScalar.eq_of_exp_eq_and_sector_margin (ell + δ) lam (t + 1)
    (by linarith) hhexp hsector halias_margin
  rw [show ell - lam = -δ by rw [hnoalias]; ring, norm_neg]
  apply (div_le_iff₀ hden).mpr
  have hleft : 4 * d ≤ 16 * t * d := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hd]
  exact hδ.trans (hleft.trans (le_mul_of_one_le_right (by positivity) (by simp)))

/-- The sample angle at a finite Fourier node. -/
noncomputable def nodeAngle (m j : ℕ) : ℝ := (j : ℝ) * (2 * Real.pi / m)

/-- The Fourier node in Appendix A. -/
noncomputable def node (m j : ℕ) : ℂ :=
  Complex.exp ((nodeAngle m j : ℂ) * Complex.I)

/-- The real logarithmic shift in the noisy target at a sample angle. -/
noncomputable def noisyShift (D k : ℝ) : ℝ := 2 * D * (Real.cos k - 1)

theorem node_pow (m j : ℕ) (hm : m ≠ 0) : node m j ^ m = 1 := by
  rw [node, ← Complex.exp_natCast_mul]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hangle : (m : ℂ) * ((nodeAngle m j : ℂ) * Complex.I) =
      (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold nodeAngle
    push_cast
    field_simp
  rw [hangle, Complex.exp_nat_mul_two_pi_mul_I]

theorem noisyShiftTarget_node (D : ℝ) (m j : ℕ) :
    noisyShiftTarget D (node m j) =
      Complex.exp ((noisyShift D (nodeAngle m j) : ℂ) + (nodeAngle m j : ℂ) * Complex.I) := by
  let k := nodeAngle m j
  have hshift : node m j + node m j ^ (-1 : ℤ) - 2 =
      ((2 * (Real.cos k - 1) : ℝ) : ℂ) := by
    change Complex.exp ((k : ℂ) * Complex.I) +
      Complex.exp ((k : ℂ) * Complex.I) ^ (-1 : ℤ) - 2 = _
    rw [zpow_neg_one, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg]
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp only [noisyShiftTarget, hshift]
  rw [Complex.exp_add, mul_comm]
  congr 1
  change Complex.exp ((D : ℂ) * ↑(2 * (Real.cos k - 1))) =
    Complex.exp ((noisyShift D k : ℝ) : ℂ)
  rw [noisyShift]
  congr 1
  push_cast
  ring

/-- Eq. (A3) at each literal Fourier node for every characteristic root of the
physical tilted generator, with Appendix A's own quotient-size bound.
The node count can in particular be the Appendix's `(q+1)(R*q+1)`. -/
theorem tilted_root_node_norm_sub_div_le {q R m N j : ℕ} (model : Model q R)
    (D : ℝ) (hD : 0 ≤ D) (hq : 0 < q) (hj : j < N)
    (hm : 128 * (1 + D) * (q : ℝ) * (N : ℝ) ^ 2 ≤ m) (lam : ℂ)
    (hroot : (model.tilted (node m j)).charpoly.IsRoot lam) :
    let k := nodeAngle m j
    let a := noisyShift D k
    ‖(a : ℂ) + (k : ℂ) * Complex.I - lam‖ / (1 + ‖lam - a‖) ≤
      16 * (m : ℝ) * q *
        ‖noisyShiftTarget D (node m j) - Complex.exp lam‖ := by
  intro k a
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj.le
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm0 : m ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hmpos)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have : NeZero m := ⟨hm0⟩
  let t : ℝ := (m : ℝ) * q
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hm1 hq1
  have hk0 : 0 ≤ k := by dsimp [k, nodeAngle]; positivity
  have hkm : k * m ≤ 8 * N := by
    have hk_eq : k * m = (j : ℝ) * (2 * Real.pi) := by
      dsimp [k, nodeAngle]
      field_simp
    rw [hk_eq]
    exact mul_le_mul hj' (by linarith [Real.pi_le_four]) (by positivity) hN.le
      |>.trans_eq (mul_comm _ _)
  have hkb : 16 * (1 + D) * q * N * k ≤ 1 := by
    have hh := (mul_le_mul_of_nonneg_left hm hk0).trans hkm
    apply (mul_le_mul_iff_of_pos_right (show 0 < 8 * (N : ℝ) by positivity)).mp
    linarith only [hh]
  have hfactor : (1 : ℝ) ≤ (1 + D) * q * N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hq1) hN1
  have hk1 : k ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hfactor hk0
    linarith only [hkb, hh, hk0]
  have hma : 0 ≤ -a := by
    dsimp [a, noisyShift]
    nlinarith [mul_nonneg hD (sub_nonneg.mpr (Real.cos_le_one k))]
  have haq : -a ≤ D * k ^ 2 := by
    dsimp [a, noisyShift]
    have hh := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := k)) hD
    linarith only [hh]
  have h16 : 16 * D * q * N * k ≤ 1 := by
    calc
      16 * D * q * N * k ≤ 16 * (1 + D) * q * N * k := by
        gcongr
        linarith
      _ ≤ 1 := hkb
  have hta : t * (-a) ≤ 1 / 2 := by
    calc
      t * (-a) ≤ t * (D * k ^ 2) := mul_le_mul_of_nonneg_left haq (by positivity)
      _ = (k * m) * (D * q * k) := by dsimp [t]; ring
      _ ≤ (8 * N) * (D * q * k) := mul_le_mul_of_nonneg_right hkm (by positivity)
      _ ≤ 1 / 2 := by linarith only [h16]
  have ha : -(1 / 2 : ℝ) ≤ a := by
    have hh := mul_le_mul_of_nonneg_right ht hma
    linarith only [hh, hta]
  have hmargin : (t + 1) * (-a) + |k| ≤ 2 := by
    rw [abs_of_nonneg hk0]
    linarith only [hta, ha, hk1]
  have hsector : |lam.im| ≤ (t + 1) * (-lam.re) := by
    simpa [Fintype.card_prod, ZMod.card, t] using
      C153.QuotientSector.tilted_root_of_unity_charpoly_sector
        model (node m j) lam (node_pow m j hm0) hroot
  rw [noisyShiftTarget_node]
  simpa only [t, mul_assoc] using
    norm_sub_div_le a k t lam ht ha (by simpa only [abs_of_nonneg hk0]) hsector hmargin

end C153.QuantitativeAlias
