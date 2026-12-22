/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153NegativeParity
/-! # The exact fast factor across the circle and its bound at i -/

@[expose] public section

noncomputable section
open scoped lp NNReal Topology
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

theorem s_pos_of_six {s : ℝ≥0} (hs : 6 ≤ s) : 0 < s :=
  (by norm_num : (0 : ℝ≥0) < 6).trans_le hs

theorem familyP_pos {s : ℝ≥0} (hs : 0 < s) : 0 < familyP s := by
  rw [familyP_eq hs]
  positivity

theorem familyP_le_half {s : ℝ≥0} (hs : 6 ≤ s) : familyP s ≤ 1 / 2 := by
  have hsr : (6 : ℝ) ≤ s := by exact_mod_cast hs
  rw [familyP_eq (s_pos_of_six hs), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((s : ℝ) - 6)]

theorem familyU_bounds {s : ℝ≥0} (hs : 6 ≤ s) : 0 ≤ familyU s ∧ familyU s ≤ 1 / 36 := by
  have hsr : (6 : ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨mul_nonneg (familyP_pos (s_pos_of_six hs)).le (by linarith [familyP_le_half hs]), ?_⟩
  exact (familyU_le (s_pos_of_six hs)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [sq_nonneg ((s : ℝ) - 6)]))

/-- The true fast discriminant and the principal root on the right half-plane. -/
def fastDiscriminant (s : ℝ≥0) (z : ℂ) : ℂ := 1 + 4 * (familyU s : ℂ) * (z ^ 2 - 1)

/-- The principal fast spectral square root for the actual parameter family. -/
def wFast (s : ℝ≥0) (z : ℂ) : ℂ := fastRoot (familyP s) z

/-- The fast observation correction coefficient on the principal branch. -/
def etaFast (s : ℝ≥0) (z : ℂ) : ℂ := fastEta (familyP s) z (wFast s z)

/-- The leading fast eigenvalue at the given physical Fourier point. -/
def lambdaFast (s : ℝ≥0) (z : ℂ) : ℂ := fastLead (attemptRate s) (wFast s z)

/-- The secondary fast eigenvalue after subtracting the spectral separation. -/
def muFast (s : ℝ≥0) (z : ℂ) : ℂ := lambdaFast s z - (attemptRate s : ℂ) * wFast s z

/-- The normalized fast observation factor after removing the leading exponential. -/
def fastH (s : ℝ≥0) (z : ℂ) : ℂ :=
  1 + etaFast s z * (1 - Complex.exp (-(attemptRate s : ℂ) * wFast s z))

theorem wFast_eq_sqrt (s : ℝ≥0) (z : ℂ) :
    wFast s z = Complex.sqrt (fastDiscriminant s z) := by
  simp [wFast, fastDiscriminant, fastRoot, familyU]

theorem wFast_square (s : ℝ≥0) (z : ℂ) : wFast s z ^ 2 = fastDiscriminant s z := by
  simpa only [fastDiscriminant, wFast, familyU, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one] using fastRoot_sq (familyP s) z

private theorem u_weight_le {s : ℝ≥0} (hu : 0 ≤ familyU s) {x : ℂ} (hx : ‖x‖ ≤ 2) :
    ‖(4 : ℂ) * (familyU s : ℂ) * x‖ ≤ 8 * familyU s := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
  have hn : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hn]
  calc
    _ ≤ 4 * familyU s * 2 := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

theorem fastDiscriminant_perturbation {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖fastDiscriminant s z - 1‖ ≤ 8 * familyU s := by
  rw [fastDiscriminant, add_sub_cancel_left]
  apply u_weight_le (familyU_bounds hs).1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_one]
  nlinarith [norm_nonneg z]

theorem fastDiscriminant_re_pos {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < (fastDiscriminant s z).re := by
  have h := (Complex.abs_re_le_norm (fastDiscriminant s z - 1)).trans
    (fastDiscriminant_perturbation hs hz)
  rw [Complex.sub_re, Complex.one_re] at h
  linarith [(abs_le.mp h).1, (familyU_bounds hs).2]

theorem wFast_re_pos {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < (wFast s z).re := by
  have hp : 0 < Real.sqrt ((‖fastDiscriminant s z‖ + (fastDiscriminant s z).re) / 2) := by
    apply Real.sqrt_pos.2
    have h := fastDiscriminant_re_pos hs hz
    positivity
  rw [wFast_eq_sqrt, Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simpa [Complex.mul_re, Complex.mul_im] using hp

theorem wFast_ne_zero {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    wFast s z ≠ 0 := by
  have hp := wFast_re_pos hs hz
  intro h
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

private theorem wFast_sub_one_le {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖wFast s z - 1‖ ≤ 8 * familyU s := by
  have hr := Complex.re_le_norm (wFast s z + 1)
  have h₁ : 1 ≤ ‖wFast s z + 1‖ := by
    rw [Complex.add_re, Complex.one_re] at hr
    linarith [wFast_re_pos hs hz]
  calc
    _ ≤ ‖wFast s z - 1‖ * ‖wFast s z + 1‖ := le_mul_of_one_le_right (norm_nonneg _) h₁
    _ = ‖fastDiscriminant s z - 1‖ := by
      have he : (wFast s z - 1) * (wFast s z + 1) = wFast s z ^ 2 - 1 := by ring
      rw [← norm_mul, he, wFast_square]
    _ ≤ _ := fastDiscriminant_perturbation hs hz

theorem etaFast_norm_le {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖etaFast s z‖ ≤ 2 / 7 := by
  let A := fastNumerator (familyP s) z
  let w := wFast s z
  have hw := wFast_ne_zero hs hz
  have hrw := wFast_sub_one_le hs hz
  have hnormalized : etaFast s z = (A - w) / (2 * w) := by
    change (A / w - 1) / 2 = _
    have h : A / w - 1 = (A - w) / w := by rw [sub_div, div_self hw]
    rw [h, div_div, mul_comm w 2]
  have ha : ‖A - 1‖ ≤ 8 * familyU s := by
    have h₀ : ‖z - 1‖ ≤ 2 := by
      have h := norm_sub_le z (1 : ℂ)
      rw [norm_one] at h
      linarith
    simpa only [A, fastNumerator, familyU, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, add_sub_cancel_left] using u_weight_le (familyU_bounds hs).1 h₀
  have haw : ‖A - w‖ ≤ 16 * familyU s := by
    have hid : A - w = (A - 1) - (w - 1) := by ring
    rw [hid]
    linarith [norm_sub_le (A - 1) (w - 1), ha, hrw]
  have hwl : 7 / 9 ≤ ‖w‖ := by
    have h := norm_sub_le w (w - 1)
    rw [sub_sub_cancel, norm_one] at h
    linarith [hrw, (familyU_bounds hs).2]
  rw [hnormalized, norm_div, norm_mul]
  have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hn, div_le_iff₀ (by linarith : 0 < 2 * ‖w‖)]
  linarith [haw, hwl, (familyU_bounds hs).2]

theorem fastH_re_pos {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < (fastH s z).re := by
  have ha : 0 < attemptRate s := by
    have := s_pos_of_six hs
    unfold attemptRate
    positivity
  have hw := wFast_re_pos hs hz
  have hE : ‖Complex.exp (-(attemptRate s : ℂ) * wFast s z)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul,
      sub_zero, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg ha.le hw.le)
  have hunit : ‖1 - Complex.exp (-(attemptRate s : ℂ) * wFast s z)‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) (Complex.exp (-(attemptRate s : ℂ) * wFast s z))
    rw [norm_one] at h
    linarith
  let x := etaFast s z * (1 - Complex.exp (-(attemptRate s : ℂ) * wFast s z))
  have hx : ‖x‖ ≤ 4 / 7 := by
    dsimp only [x]
    rw [norm_mul]
    exact (mul_le_mul (etaFast_norm_le hs hz) hunit
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hxr := (Complex.abs_re_le_norm x).trans hx
  change 0 < (1 + x).re
  rw [Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp hxr).1]

/-- The physical time-one fast law factors through the right-half-plane
residual wherever its Fourier evaluation is taken on the circle. -/
theorem fast_timeOne_factored {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ = 1) :
    massFourier z hz (fastLaw s (s ^ 3) 1) = Complex.exp (lambdaFast s z) * fastH s z := by
  have hs₀ := s_pos_of_six hs
  have h := fastLaw_physical_spectra hs₀ (pow_pos hs₀ 3) 1 hz
    (wFast_ne_zero hs hz.le) (by
      simpa only [fastDiscriminant, familyU, familyP, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, mul_assoc] using wFast_square s z)
  change massFourier z hz (fastLaw s (s ^ 3) 1) =
    (1 + etaFast s z) * Complex.exp (((1 : ℝ≥0) : ℝ) * lambdaFast s z) -
    etaFast s z * Complex.exp (((1 : ℝ≥0) : ℝ) * muFast s z) at h
  have he : Complex.exp (muFast s z) =
      Complex.exp (lambdaFast s z) * Complex.exp (-(attemptRate s : ℂ) * wFast s z) := by
    rw [muFast, sub_eq_add_neg, Complex.exp_add, neg_mul]
  rw [h, fastH]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, he]
  ring

/-- Nonvanishing is proved for the actual fast Fourier curve. -/
theorem fast_timeOne_nonzero {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ = 1) :
    massFourier z hz (fastLaw s (s ^ 3) 1) ≠ 0 := by
  rw [fast_timeOne_factored hs hz]
  exact mul_ne_zero (Complex.exp_ne_zero _) (fun h ↦ by
    have hp := fastH_re_pos hs hz.le
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl _ hp))

private theorem attemptRate_mul_u (s : ℝ≥0) (hs : 0 < s) :
    attemptRate s * familyU s = (s : ℝ) * (1 - familyP s) := by
  have ha : 0 < attemptRate s := by unfold attemptRate; positivity
  rw [familyU, ← mul_assoc]
  have h : attemptRate s * familyP s = (s : ℝ) := by
    change attemptRate s * ((s : ℝ) / attemptRate s) = _
    exact mul_div_cancel₀ _ ha.ne'
  rw [h]

theorem norm_I_eq_one : ‖Complex.I‖ = 1 := Complex.norm_I

private theorem wFast_at_I {s : ℝ≥0} (hs : 6 ≤ s) :
    wFast s Complex.I = (Real.sqrt (1 - 8 * familyU s) : ℂ) := by
  rw [wFast_eq_sqrt]
  have h : fastDiscriminant s Complex.I = ((1 - 8 * familyU s : ℝ) : ℂ) := by
    rw [fastDiscriminant, Complex.I_sq]
    push_cast
    ring
  rw [h, Complex.sqrt_of_nonneg]
  · simp only [Complex.ofReal_re]
  · have hc : 0 ≤ 1 - 8 * familyU s := by linarith [(familyU_bounds hs).2]
    exact_mod_cast hc

/-- Only the actual Fourier point i is needed for the printed upper gap. -/
theorem fast_timeOne_norm_at_I {s : ℝ≥0} (hs : 6 ≤ s) :
    ‖massFourier Complex.I norm_I_eq_one (fastLaw s (s ^ 3) 1)‖ ≤
      2 * Real.exp (-(s : ℝ) / 2) := by
  let w := Real.sqrt (1 - 8 * familyU s)
  let a := attemptRate s
  let u := familyU s
  have hs₀ := s_pos_of_six hs
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs₀
  have ha : (s : ℝ) ≤ a := by unfold a attemptRate; exact le_add_of_nonneg_right (by positivity)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hu₀ : 0 ≤ u := (familyU_bounds hs).1
  have hw₂ : w ^ 2 = 1 - 8 * u := Real.sq_sqrt (by linarith [(familyU_bounds hs).2])
  have hw₁ : w ≤ 1 := by nlinarith [sq_nonneg (w - 1)]
  have hwv : 4 * u ≤ 1 - w := by
    have h := mul_le_mul_of_nonneg_left (show 1 + w ≤ 2 by linarith) (sub_nonneg.mpr hw₁)
    nlinarith
  have hV : (s : ℝ) / 2 ≤ a * u := by
    change (s : ℝ) / 2 ≤ attemptRate s * familyU s
    rw [attemptRate_mul_u s hs₀]
    nlinarith [mul_nonneg hsr.le (sub_nonneg.mpr (familyP_le_half hs))]
  have hLam : (lambdaFast s Complex.I).re ≤ -(s : ℝ) / 2 := by
    rw [lambdaFast, fastLead, wFast_at_I hs]
    have he : (((attemptRate s : ℂ) / 2 * ((w : ℂ) - 1))).re = (a / 2) * (w - 1) := by
      simp [a, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    change ((a : ℂ) / 2 * ((w : ℂ) - 1)).re ≤ _
    rw [he]
    have h := mul_le_mul_of_nonneg_left (show w - 1 ≤ -4 * u by linarith)
      (div_nonneg (hsr.le.trans ha) (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith
  have hMu : (muFast s Complex.I).re ≤ -(s : ℝ) / 2 := by
    rw [muFast, lambdaFast, fastLead, wFast_at_I hs]
    have he : ((a : ℂ) / 2 * ((w : ℂ) - 1) - (a : ℂ) * w).re =
        a / 2 * (w - 1) - a * w := by
      simp [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    change ((a : ℂ) / 2 * ((w : ℂ) - 1) - (a : ℂ) * w).re ≤ _
    rw [he]
    nlinarith [mul_nonneg (hsr.le.trans ha) hw₀]
  have h := fastLaw_physical_spectra hs₀ (pow_pos hs₀ 3) 1 norm_I_eq_one
    (wFast_ne_zero hs norm_I_eq_one.le) (by
      simpa only [fastDiscriminant, familyU, familyP, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, mul_assoc] using wFast_square s Complex.I)
  change massFourier Complex.I norm_I_eq_one (fastLaw s (s ^ 3) 1) =
    (1 + etaFast s Complex.I) * Complex.exp (((1 : ℝ≥0) : ℝ) * lambdaFast s Complex.I) -
    etaFast s Complex.I * Complex.exp (((1 : ℝ≥0) : ℝ) * muFast s Complex.I) at h
  rw [h]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have haη := etaFast_norm_le hs norm_I_eq_one.le
  have hC : ‖1 + etaFast s Complex.I‖ ≤ 1 + 2 / 7 := by
    have he := norm_add_le (1 : ℂ) (etaFast s Complex.I)
    rw [norm_one] at he
    linarith
  calc
    _ ≤ ‖1 + etaFast s Complex.I‖ * Real.exp (-(s : ℝ) / 2) +
          ‖etaFast s Complex.I‖ * Real.exp (-(s : ℝ) / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hLam) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hMu) (norm_nonneg _))
    _ ≤ _ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith

end C153.SharpWitness
