/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A quantitative comparison of two centered dispersion branches

For a pair of spatial symbols, adding a common rest mass leaves their difference
unchanged. Passing to squared phases changes this conclusion. The secant of
the centered time law is flatter on the higher branch. All constants below
are bounds on that secant, with no series truncation in the evolution.
-/

@[expose] public section

namespace LeanLorentz

private theorem small_sine_bounds (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (1 - x ^ 2 / 6) * x ≤ Real.sin x ∧
      Real.sin x ≤ (1 - x ^ 2 / 12) * x := by
  refine ⟨by linarith [Real.sin_ge_sub_cube hx.1], ?_⟩
  have h0 : 0 ≤ x / 4 := by linarith [hx.1]
  have h1 : x / 4 ≤ 1 := by linarith [hx.2]
  have hs : 5 / 6 * (x / 4) ≤ Real.sin (x / 4) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) h0
    nlinarith only [Real.sin_ge_sub_cube h0, h]
  have hc : Real.cos (x / 2) ≤ 1 - x ^ 2 / 12 := by
    have heq : Real.cos (x / 2) = 1 - 2 * Real.sin (x / 4) ^ 2 := by
      rw [← Real.cos_two_mul_eq_one_sub, show 2 * (x / 4) = x / 2 by ring]
    rw [heq]
    nlinarith only [pow_le_pow_left₀ (by positivity) hs 2, sq_nonneg x]
  have hcos := Real.cos_nonneg_of_mem_Icc (x := x / 2)
    ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
  have hh : Real.sin (x / 2) ≤ x / 2 :=
    (le_abs_self _).trans (by simpa only [abs_of_nonneg (show 0 ≤ x / 2 by linarith [hx.1])]
      using (Real.abs_sin_le_abs (x := x / 2)))
  have he : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul, show 2 * (x / 2) = x by ring]
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hh hcos, mul_le_mul_of_nonneg_left hc hx.1]

/-- The loss in the secant of the cosine law is quadratic in phase. -/
theorem centered_secant_bounds (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a ≤ b) :
    (1 - b ^ 2 / 3) * (b ^ 2 - a ^ 2) ≤ 2 * (Real.cos a - Real.cos b) ∧
    2 * (Real.cos a - Real.cos b) ≤ (1 - a ^ 2 / 12) * (b ^ 2 - a ^ 2) := by
  let p := (b + a) / 2
  let q := (b - a) / 2
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [p]; constructor <;> linarith [ha.1, hb.2]
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [q]; constructor <;> linarith [ha.1, hb.2]
  have hcos : 2 * (Real.cos a - Real.cos b) = 4 * (Real.sin p * Real.sin q) := by
    conv_lhs =>
      rw [show a = p - q by dsimp [p, q]; ring, show b = p + q by dsimp [p, q]; ring]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hs : b ^ 2 - a ^ 2 = 4 * (p * q) := by dsimp [p, q]; ring
  have hlow (u : ℝ) (hu : u ∈ Set.Icc 0 1) (hub : u ≤ b) :
      (1 - b ^ 2 / 6) * u ≤ Real.sin u := by
    apply le_trans _ (small_sine_bounds u hu).1
    exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hu.1 hub 2]) hu.1
  have hl : 0 ≤ 1 - b ^ 2 / 6 := by nlinarith [hb.1, hb.2]
  have hq0 := Real.sin_nonneg_of_nonneg_of_le_pi hq.1 (hq.2.trans (by linarith [Real.pi_gt_three]))
  have hpq := mul_nonneg hp.1 hq.1
  rw [hcos, hs]
  constructor
  · have hm := mul_le_mul (hlow p hp (by dsimp [p]; linarith))
      (hlow q hq (by dsimp [q]; linarith [ha.1, hb.1])) (mul_nonneg hl hq.1)
      (Real.sin_nonneg_of_nonneg_of_le_pi hp.1 (hp.2.trans (by linarith [Real.pi_gt_three])))
    nlinarith only [hm, mul_nonneg (sq_nonneg (b ^ 2)) hpq]
  · have hp' := (small_sine_bounds p hp).2.trans
      (mul_le_mul_of_nonneg_right (show 1 - p ^ 2 / 12 ≤ 1 - a ^ 2 / 12 by
        linarith [pow_le_pow_left₀ ha.1 (show a ≤ p by dsimp [p]; linarith) 2]) hp.1)
    have hq' : Real.sin q ≤ q := (le_abs_self _).trans
      (by simpa only [abs_of_nonneg hq.1] using (Real.abs_sin_le_abs (x := q)))
    have hm := mul_le_mul hp' hq' hq0
      (mul_nonneg (by nlinarith [ha.1, ha.2]) hp.1)
    linarith only [hm]

/-- The low positive-frequency branch, including its zero endpoint.
The argument N is the squared native rate before temporal discretization. -/
def LowCentered (dt N u : ℝ) : Prop :=
  u ∈ Set.Icc (0 : ℝ) 1 ∧ 2 * (1 - Real.cos u) = dt ^ 2 * N

/-- The phase band is inhabited and single valued throughout a common step range. -/
theorem lowCentered_exists_unique (dt N : ℝ) (hd : 0 < dt) (hdt : dt ≤ 1 / 40)
    (hn : 0 ≤ N) (hN : N ≤ 364) :
    ∃! u, LowCentered dt N u := by
  have h0 : 0 ≤ dt ^ 2 * N := by positivity
  have h1 : dt ^ 2 * N ≤ 2 * (1 - Real.cos 1) := by
    have h := (centered_secant_bounds 0 1 ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ zero_le_one).1
    rw [Real.cos_zero] at h
    have ht := mul_le_mul (pow_le_pow_left₀ hd.le hdt 2) hN hn (by norm_num)
    norm_num at h ht
    linarith
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (f := fun t => 2 * (1 - Real.cos t))
    zero_le_one (by fun_prop) (show dt ^ 2 * N ∈ Set.Icc
      (2 * (1 - Real.cos 0)) (2 * (1 - Real.cos 1)) from ⟨by simpa using h0, h1⟩)
  refine ⟨u, ⟨hu, he⟩, ?_⟩
  intro v hv
  apply Real.strictAntiOn_cos.injOn
    ⟨hv.1.1, hv.1.2.trans (by linarith [Real.pi_gt_three])⟩
    ⟨hu.1, hu.2.trans (by linarith [Real.pi_gt_three])⟩
  change 2 * (1 - Real.cos u) = _ at he
  linarith only [hv.2, he]

theorem LowCentered.square_bounds {dt N a : ℝ} (ha : LowCentered dt N a) :
    dt ^ 2 * N ≤ a ^ 2 ∧ a ^ 2 ≤ 3 / 2 * (dt ^ 2 * N) := by
  have h := centered_secant_bounds 0 a ⟨le_rfl, zero_le_one⟩ ha.1 ha.1.1
  rw [Real.cos_zero, ha.2] at h
  have hsq : a ^ 2 ≤ 1 := by nlinarith [ha.1.1, ha.1.2]
  constructor
  · linarith only [h.2]
  · nlinarith only [h.1, mul_le_mul_of_nonneg_right hsq (sq_nonneg a)]

theorem LowCentered.ordered {dt X Y a b : ℝ} (ha : LowCentered dt X a)
    (hb : LowCentered dt Y b) (hxy : X ≤ Y) : a ≤ b := by
  by_contra! h
  have hcos := Real.strictAntiOn_cos
    (show b ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨hb.1.1, hb.1.2.trans (by linarith [Real.pi_gt_three])⟩)
    ⟨ha.1.1, ha.1.2.trans (by linarith [Real.pi_gt_three])⟩ h
  linarith only [ha.2, hb.2, hcos, mul_le_mul_of_nonneg_left hxy (sq_nonneg dt)]

/-- A relative estimate on a difference of squared phases. It remains useful
when the two symbols are arbitrarily close to each other. -/
theorem LowCentered.difference {dt X Y a b : ℝ} (ha : LowCentered dt X a)
    (hb : LowCentered dt Y b) (hx : 0 ≤ X) (hxy : X ≤ Y) :
    let D := dt ^ 2 * (Y - X)
    (1 + dt ^ 2 * X / 12) * D ≤ b ^ 2 - a ^ 2 ∧
      b ^ 2 - a ^ 2 ≤ (1 + dt ^ 2 * Y) * D := by
  let D := dt ^ 2 * (Y - X)
  let G := b ^ 2 - a ^ 2
  have hab := ha.ordered hb hxy
  have hg : 0 ≤ G := sub_nonneg.mpr (pow_le_pow_left₀ ha.1.1 hab 2)
  have h := centered_secant_bounds a b ha.1 hb.1 hab
  have he : 2 * (Real.cos a - Real.cos b) = D := by
    unfold D
    linarith only [ha.2, hb.2]
  rw [he] at h
  change (1 - b ^ 2 / 3) * G ≤ D ∧ D ≤ (1 - a ^ 2 / 12) * G at h
  have hdg : D ≤ G := by nlinarith only [h.2, mul_nonneg (sq_nonneg a) hg]
  have hgd : G ≤ 3 / 2 * D := by
    have hsq : b ^ 2 ≤ 1 := by nlinarith [hb.1.1, hb.1.2]
    nlinarith only [h.1, mul_le_mul_of_nonneg_right hsq hg]
  change (1 + dt ^ 2 * X / 12) * D ≤ G ∧ G ≤ (1 + dt ^ 2 * Y) * D
  constructor
  · have hlo := mul_le_mul_of_nonneg_right ha.square_bounds.1 hg
    nlinarith only [h.2, hlo, mul_le_mul_of_nonneg_left hdg (mul_nonneg (sq_nonneg dt) hx)]
  · have hhi := mul_le_mul_of_nonneg_right hb.square_bounds.2 hg
    have hy := mul_nonneg (sq_nonneg dt) (hx.trans hxy)
    nlinarith only [h.1, hhi, mul_le_mul_of_nonneg_left hgd hy, mul_nonneg hy hg]

/-- Squared-frequency difference in units of a common reference clock. -/
noncomputable def phaseGap (a b clock : ℝ) : ℝ := (b / clock) ^ 2 - (a / clock) ^ 2

/-- Adding the same mass square to both spatial symbols increases the measured
splitting. Both sides are quadratic in the time step relative to the native
splitting. No relation between the time step and the symbol separation is needed. -/
theorem centered_mass_excess (dt M X Y a b u v clock : ℝ)
    (hx : 0 ≤ X) (hxy : X ≤ Y) (hm : 0 ≤ M)
    (ha : LowCentered dt X a) (hb : LowCentered dt Y b)
    (hu : LowCentered dt (M + X) u) (hv : LowCentered dt (M + Y) v) :
    let D := dt ^ 2 * (Y - X) / clock ^ 2
    (M / 12 - Y) * dt ^ 2 * D ≤ phaseGap u v clock - phaseGap a b clock ∧
    phaseGap u v clock - phaseGap a b clock ≤ (M + Y) * dt ^ 2 * D := by
  have hl := ha.difference hb hx hxy
  have hh := hu.difference hv (add_nonneg hm hx) (by linarith)
  dsimp only at hl hh
  have hp := mul_nonneg (mul_nonneg (sq_nonneg dt) hx)
    (mul_nonneg (sq_nonneg dt) (sub_nonneg.mpr hxy))
  unfold phaseGap
  simp only [div_pow, ← sub_div, ← mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ (sq_nonneg clock)
    linarith only [hh.1, hl.2, hp]
  · apply div_le_div_of_nonneg_right _ (sq_nonneg clock)
    linarith only [hh.2, hl.1, hp]

end LeanLorentz
