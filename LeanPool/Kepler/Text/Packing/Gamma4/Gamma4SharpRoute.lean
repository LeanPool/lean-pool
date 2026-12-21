/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Gamma4Sharp, Gamma4SharpRoute, Gamma4Deriv
module

public import LeanPool.Kepler.Nli.Core.Monotone
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

/-! ### Section: `Gamma4Sharp` -/

@[expose] public section

section
namespace Kepler.Text

/-! ## Square-root normalisations -/

private theorem g4s_sqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2)]
  rw [show Real.sqrt ((2 : ℝ) ^ 2) = 2 from Real.sqrt_sq (by norm_num)]

private theorem g4s_sqrt128 : Real.sqrt 128 = 8 * Real.sqrt 2 := by
  rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 ^ 2)]
  rw [show Real.sqrt ((8 : ℝ) ^ 2) = 8 from Real.sqrt_sq (by norm_num)]

/-! ## `dihY` at the regular configuration -/

/-- `arcsin (1/3) = arctan (1/(2√2))` (PA38 kernel). -/
private theorem g4s_arcsin_third :
    Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      rw [one_div_pow, mul_pow, hsq2]; norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]; norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]
    field_simp
  rw [← hs]
  obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
  exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩

/-- The regular-tetrahedron dihedral: `dih_y 2 2 2 2 2 2 = arccos (1/3)`.
Proof route as PA38 (`p38_dihY222222`): `delta_x = 128`, `delta_x4 = 16`,
the `atn2` argument pair is `(32√2, −16)` on the `|y| < x` branch, and
`arctan (1/(2√2)) = arcsin (1/3)`. -/
private theorem g4s_dihY222222 : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]
    norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := g4s_arcsin_third
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]
      calc (16 : ℝ) = 16 * 1 := by ring
        _ < 16 * (2 * Real.sqrt 2) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 32 * Real.sqrt 2 := by ring
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by
      field_simp
      ring
    simp only [atn2, hbr, ite_true, hconv, Real.arctan_neg, ← hθ]
  rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]
  ring

/-! ## The `arctan (1/√2) = arccos(1/3)/2` bridge -/

/-- `2 · arctan (1/√2) = arccos (1/3)`: both sides lie in `[0, π]` and have
cosine `1/3` (`cos_two_mul` + `cos_arctan`). -/
private theorem g4s_arctan_half :
    2 * Real.arctan (1 / Real.sqrt 2) = Real.arccos (1 / 3) := by
  have hcos : Real.cos (2 * Real.arctan (1 / Real.sqrt 2)) = 1 / 3 := by
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hden : (1 : ℝ) + (1 / Real.sqrt 2) ^ 2 = 3 / 2 := by
      have e1 : (1 / Real.sqrt 2) ^ 2 = 1 / Real.sqrt 2 ^ 2 := by rw [one_div_pow]
      rw [e1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hden]
    have hs : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    rw [show (1 / Real.sqrt (3 / 2)) ^ 2 = 1 / (3 / 2) by rw [one_div_pow, hs]]
    norm_num
  have hcosA : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hmem1 : 2 * Real.arctan (1 / Real.sqrt 2) ∈ Set.Icc 0 Real.pi := by
    constructor
    · have hpos : 0 < Real.arctan (1 / Real.sqrt 2) :=
        Real.arctan_pos.mpr (by positivity)
      linarith
    · have hlt : Real.arctan (1 / Real.sqrt 2) < Real.pi / 2 :=
        Real.arctan_lt_pi_div_two _
      linarith
  have hmem2 : Real.arccos (1 / 3) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  exact Real.injOn_cos hmem1 hmem2 (by rw [hcos, hcosA])

/-! ## `lmfun` at the cutoff -/

private theorem g4s_lmfun_one : lmfun (2 / 2) = 1 := by
  norm_num [lmfun, h0]

/-- `tau0 = 4π − 20·sol0 > 0`, from `arccos(1/3) ≤ π/2 − 1/3` (the same
`sin x < x` chain PA20 `HJKDESR1a_1cell` runs). -/
private theorem g4s_tau0_pos : 0 < tau0 := by
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have ha : Real.arccos (1 / 3) ≤ Real.pi / 2 - 1 / 3 := by
    have hsin : Real.sin (1 / 3) ≤ 1 / 3 := le_of_lt (Real.sin_lt (by norm_num))
    have hcw : Real.cos (Real.pi / 2 - 1 / 3) = Real.sin (1 / 3) :=
      Real.cos_pi_div_two_sub (1 / 3)
    have hstep : Real.arccos (1 / 3)
        ≤ Real.arccos (Real.cos (Real.pi / 2 - 1 / 3)) :=
      Real.arccos_le_arccos (hcw.trans_le hsin)
    rw [Real.arccos_cos (by linarith) (by linarith)] at hstep
    exact hstep
  have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
  have h0' : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  rw [h0, h0']
  linarith

/-- `lmfun (√2) = 0`: the `√2 > h0 = 1.26` branch. -/
theorem lmfun_sqrt8_div_two : lmfun (Real.sqrt 8 / 2) = 0 := by
  have hs : Real.sqrt 8 / 2 = Real.sqrt 2 := by
    rw [g4s_sqrt8]; ring
  rw [hs]
  have hgt : h0 < Real.sqrt 2 := by
    have hsq : h0 ^ 2 < 2 := by norm_num [h0]
    exact Real.lt_sqrt_of_sq_lt hsq
  change (if Real.sqrt 2 ≤ h0 then (h0 - Real.sqrt 2) / (h0 - 1) else 0) = 0
  rw [ite_eq_right (by linarith)]

/-! ## Corner 1: the all-2s configuration -/

/-- The `vol4f` side at the all-2s point, in factored form. -/
private theorem g4s_vol4f_regular :
    vol4f 2 2 2 2 2 2 lmfun =
      (8 * Real.sqrt 2 / (Real.pi * tau0)) *
        (2 * sol0 ^ 2 - (6 * sol0 - Real.pi) * Real.arccos (1 / 3)) := by
  have ha : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := g4s_dihY222222
  have hsol : solY 2 2 2 2 2 2 = sol0 := by
    simp only [solY, ha, sol0]; ring
  have hl : lmfun (2 / 2) = 1 := g4s_lmfun_one
  have htau : tau0 ≠ 0 := ne_of_gt g4s_tau0_pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold vol4f
  simp only [hsol, ha, hl]
  unfold mm1 mm2
  rw [g4s_sqrt8]
  field_simp
  ring

/-- The closing arithmetic identity of the regular corner:
`12·(2·sol0² − (6·sol0−π)·arccos(1/3)) = π·tau0`. -/
private theorem g4s_key_regular :
    2 * sol0 ^ 2 - (6 * sol0 - Real.pi) * Real.arccos (1 / 3) =
      Real.pi * tau0 / 12 := by
  have h : 12 * (2 * sol0 ^ 2 - (6 * sol0 - Real.pi) * Real.arccos (1 / 3))
      = Real.pi * tau0 := by
    simp only [sol0, tau0]
    ring
  rw [eq_div_iff (by norm_num : (12 : ℝ) ≠ 0), mul_comm]
  exact h

theorem gamma4_at_regular : gamma4fgcy 2 2 2 2 2 2 lmfun = 0 := by
  have hvY : volY 2 2 2 2 2 2 = Real.sqrt 8 / 3 := by
    unfold volY volXf
    norm_num [deltaX]
    rw [g4s_sqrt128, g4s_sqrt8]
    ring
  have htau : tau0 ≠ 0 := ne_of_gt g4s_tau0_pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold gamma4fgcy
  rw [hvY, g4s_vol4f_regular, g4s_key_regular, g4s_sqrt8]
  field_simp
  ring

/-! ## Corner 2: the `y1 = √8` configuration

At `y = (√8, 2, 2, 2, 2, 2)` the `x`-space edge squares are `(8,4,4,4,4,4)`
up to permutation; three dihedral values occur, according to the slot of
the `8` (all with `delta_x = 128`):

* slot 1 (`delta_x4 = 0`): `dih = π/2`;
* slots 2,3,5,6 (`delta_x4 = 32`): `dih = π/2 − arccos(1/3)/2`
  (the `|y| < x` branch gives `arctan (1/√2)`, and
  `2·arctan(1/√2) = arccos(1/3)`);
* slot 4 (`delta_x4 = −16`): `dih = π − arccos(1/3)`
  (`arctan (1/(2√2)) = arcsin(1/3)`). -/

/-- Class A: the `8` in slot 1 (`delta_x = 128`, `delta_x4 = 0`). -/
private theorem g4s_dihXf_A {x2 x3 x4 x5 x6 : ℝ}
    (hd : deltaX 8 x2 x3 x4 x5 x6 = 128)
    (hd4 : deltaX4 8 x2 x3 x4 x5 x6 = 0) :
    dihXf 8 x2 x3 x4 x5 x6 = Real.pi / 2 := by
  have hs : Real.sqrt (4 * 8 * deltaX 8 x2 x3 x4 x5 x6) = 64 := by
    rw [hd, show (4 : ℝ) * 8 * 128 = 64 ^ 2 by norm_num,
      show Real.sqrt ((64 : ℝ) ^ 2) = 64 from Real.sqrt_sq (by norm_num)]
  unfold dihXf
  rw [hs, hd4, neg_zero, atn2, ite_eq_left (by norm_num), zero_div, Real.arctan_zero]
  ring

/-- Class B: the `8` in a slot `≠ 1,4` (`delta_x = 128`, `delta_x4 = 32`). -/
private theorem g4s_dihXf_B {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : x1 = 4)
    (hd : deltaX x1 x2 x3 x4 x5 x6 = 128)
    (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 = 32) :
    dihXf x1 x2 x3 x4 x5 x6 = Real.pi / 2 - Real.arccos (1 / 3) / 2 := by
  subst h1
  have hs : Real.sqrt (4 * 4 * deltaX 4 x2 x3 x4 x5 x6) = 32 * Real.sqrt 2 := by
    rw [hd, show (4 : ℝ) * 4 * 128 = 32 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 32 ^ 2),
      show Real.sqrt ((32 : ℝ) ^ 2) = 32 from Real.sqrt_sq (by norm_num)]
  unfold dihXf
  rw [hs, hd4]
  have h1s : (1 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
  have hbr : |(-32 : ℝ)| < 32 * Real.sqrt 2 := by
    rw [abs_of_neg (by norm_num : (-32 : ℝ) < 0), neg_neg]
    calc (32 : ℝ) = 32 * 1 := by ring
      _ < 32 * Real.sqrt 2 := mul_lt_mul_of_pos_left h1s (by norm_num)
  rw [atn2, ite_eq_left hbr]
  have hconv : (-32 : ℝ) / (32 * Real.sqrt 2) = -(1 / Real.sqrt 2) := by
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
  rw [hconv, Real.arctan_neg, ← g4s_arctan_half]
  ring

/-- Class C: the `8` in slot 4 (`delta_x = 128`, `delta_x4 = -16`). -/
private theorem g4s_dihXf_C {x1 x2 x3 x5 x6 : ℝ} (h1 : x1 = 4)
    (hd : deltaX x1 x2 x3 8 x5 x6 = 128)
    (hd4 : deltaX4 x1 x2 x3 8 x5 x6 = -16) :
    dihXf x1 x2 x3 8 x5 x6 = Real.pi - Real.arccos (1 / 3) := by
  subst h1
  have hs : Real.sqrt (4 * 4 * deltaX 4 x2 x3 8 x5 x6) = 32 * Real.sqrt 2 := by
    rw [hd, show (4 : ℝ) * 4 * 128 = 32 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 32 ^ 2),
      show Real.sqrt ((32 : ℝ) ^ 2) = 32 from Real.sqrt_sq (by norm_num)]
  unfold dihXf
  rw [hs, hd4, neg_neg]
  have hbr : |(16 : ℝ)| < 32 * Real.sqrt 2 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have h1s : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
    calc (16 : ℝ) = 16 * 1 := by ring
      _ < 16 * (2 * Real.sqrt 2) := mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      _ = 32 * Real.sqrt 2 := by ring
  rw [atn2, ite_eq_left hbr]
  have hconv : (16 : ℝ) / (32 * Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    norm_num
  rw [hconv, ← g4s_arcsin_third, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-! ### The six `dihY` values at `(√8, 2, 2, 2, 2, 2)` -/

private theorem g4s_dihY_r1 : dihY (Real.sqrt 8) 2 2 2 2 2 = Real.pi / 2 := by
  have h88 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h4 : (2 * 2 : ℝ) = 4 := by norm_num
  simp only [dihY, h88, h4]
  exact g4s_dihXf_A (by norm_num [deltaX]) (by norm_num [deltaX4])

private theorem g4s_dihY_r2 : dihY 2 2 (Real.sqrt 8) 2 2 2 =
    Real.pi / 2 - Real.arccos (1 / 3) / 2 := by
  have h88 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h4 : (2 * 2 : ℝ) = 4 := by norm_num
  simp only [dihY, h88, h4]
  exact g4s_dihXf_B rfl (by norm_num [deltaX]) (by norm_num [deltaX4])

private theorem g4s_dihY_r3 : dihY 2 (Real.sqrt 8) 2 2 2 2 =
    Real.pi / 2 - Real.arccos (1 / 3) / 2 := by
  have h88 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h4 : (2 * 2 : ℝ) = 4 := by norm_num
  simp only [dihY, h88, h4]
  exact g4s_dihXf_B rfl (by norm_num [deltaX]) (by norm_num [deltaX4])

private theorem g4s_dihY_r4 : dihY 2 2 2 (Real.sqrt 8) 2 2 =
    Real.pi - Real.arccos (1 / 3) := by
  have h88 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h4 : (2 * 2 : ℝ) = 4 := by norm_num
  simp only [dihY, h88, h4]
  exact g4s_dihXf_C rfl (by norm_num [deltaX]) (by norm_num [deltaX4])

private theorem g4s_dihY_r5 : dihY 2 2 2 2 (Real.sqrt 8) 2 =
    Real.pi / 2 - Real.arccos (1 / 3) / 2 := by
  have h88 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h4 : (2 * 2 : ℝ) = 4 := by norm_num
  simp only [dihY, h88, h4]
  exact g4s_dihXf_B rfl (by norm_num [deltaX]) (by norm_num [deltaX4])

private theorem g4s_dihY_r6 : dihY 2 2 2 2 2 (Real.sqrt 8) =
    Real.pi / 2 - Real.arccos (1 / 3) / 2 := by
  have h88 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h4 : (2 * 2 : ℝ) = 4 := by norm_num
  simp only [dihY, h88, h4]
  exact g4s_dihXf_B rfl (by norm_num [deltaX]) (by norm_num [deltaX4])

/-! ### The `solY` summands at the `√8` corner -/

private theorem g4s_solY_sqrt8_near : solY (Real.sqrt 8) 2 2 2 2 2 =
    Real.pi / 2 - Real.arccos (1 / 3) := by
  have h : solY (Real.sqrt 8) 2 2 2 2 2 =
      dihY (Real.sqrt 8) 2 2 2 2 2 + dihY 2 2 (Real.sqrt 8) 2 2 2 +
        dihY 2 (Real.sqrt 8) 2 2 2 2 - Real.pi := rfl
  rw [h, g4s_dihY_r1, g4s_dihY_r2, g4s_dihY_r3]
  ring

private theorem g4s_solY_sqrt8_far : solY 2 2 2 (Real.sqrt 8) 2 2 =
    Real.pi - 2 * Real.arccos (1 / 3) := by
  have h : solY 2 2 2 (Real.sqrt 8) 2 2 =
      dihY 2 2 2 (Real.sqrt 8) 2 2 + dihY 2 2 2 2 2 (Real.sqrt 8) +
        dihY 2 2 2 2 (Real.sqrt 8) 2 - Real.pi := rfl
  rw [h, g4s_dihY_r4, g4s_dihY_r6, g4s_dihY_r5]
  ring

/-- The `vol4f` side at the `√8` corner, in factored form. -/
private theorem g4s_vol4f_sqrt8 :
    vol4f (Real.sqrt 8) 2 2 2 2 2 lmfun =
      (2 * Real.sqrt 2 / (Real.pi * tau0)) *
        (6 * sol0 * (Real.pi - 2 * Real.arccos (1 / 3)) -
          2 * (6 * sol0 - Real.pi) * (Real.pi - Real.arccos (1 / 3))) := by
  have hl1 : lmfun (2 / 2) = 1 := g4s_lmfun_one
  have hl8 : lmfun (Real.sqrt 8 / 2) = 0 := lmfun_sqrt8_div_two
  have htau : tau0 ≠ 0 := ne_of_gt g4s_tau0_pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold vol4f
  rw [g4s_solY_sqrt8_near, g4s_solY_sqrt8_far]
  simp only [g4s_dihY_r1, g4s_dihY_r2, g4s_dihY_r3, g4s_dihY_r4, hl1, hl8,
    zero_mul]
  unfold mm1 mm2
  rw [g4s_sqrt8]
  field_simp
  ring

/-- The closing arithmetic identity of the `√8` corner. -/
private theorem g4s_key_sqrt8 :
    6 * sol0 * (Real.pi - 2 * Real.arccos (1 / 3)) -
      2 * (6 * sol0 - Real.pi) * (Real.pi - Real.arccos (1 / 3)) =
      Real.pi * tau0 / 3 := by
  have h : 18 * sol0 * (Real.pi - 2 * Real.arccos (1 / 3)) -
      6 * (6 * sol0 - Real.pi) * (Real.pi - Real.arccos (1 / 3)) =
      Real.pi * tau0 := by
    simp only [sol0, tau0]
    ring
  rw [eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)]
  linarith

theorem gamma4_at_sqrt8 : gamma4fgcy (Real.sqrt 8) 2 2 2 2 2 lmfun = 0 := by
  have h88 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h4 : (2 * 2 : ℝ) = 4 := by norm_num
  have hvY : volY (Real.sqrt 8) 2 2 2 2 2 = Real.sqrt 8 / 3 := by
    unfold volY volXf
    simp only [h88, h4]
    norm_num [deltaX]
    rw [g4s_sqrt128, g4s_sqrt8]
    ring
  have htau : tau0 ≠ 0 := ne_of_gt g4s_tau0_pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold gamma4fgcy
  rw [hvY, g4s_vol4f_sqrt8, g4s_key_sqrt8, g4s_sqrt8]
  field_simp
  ring

end Kepler.Text
end

/-! ### Section: `Gamma4SharpRoute` -/
section
namespace Kepler.Text

/-- Box predicate for the RIBCYXU sharp bank `[2,2.001]⁶`. -/
def g4sInBox (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 ≤ y1 ∧ y1 ≤ 2.001 ∧ 2 ≤ y2 ∧ y2 ≤ 2.001 ∧ 2 ≤ y3 ∧ y3 ≤ 2.001 ∧
    2 ≤ y4 ∧ y4 ≤ 2.001 ∧ 2 ≤ y5 ∧ y5 ≤ 2.001 ∧ 2 ≤ y6 ∧ y6 ≤ 2.001

private theorem g4sInBox_corner : g4sInBox 2 2 2 2 2 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Route closure for `bank_TSKAJXYRIBCYXUsharp`.**  The single unproved
slot `hmono` is coordinatewise monotonicity of `gamma4fgcy · lmfun` on the
box (numerically verified: min partial derivative `0.08217`). -/
theorem bank_TSKAJXYRIBCYXUsharp_of_mono
    (hmono : ∀ y1 y2 y3 y4 y5 y6 y1' y2' y3' y4' y5' y6' : ℝ,
      g4sInBox y1 y2 y3 y4 y5 y6 → g4sInBox y1' y2' y3' y4' y5' y6' →
      y1 ≤ y1' → y2 ≤ y2' → y3 ≤ y3' → y4 ≤ y4' → y5 ≤ y5' → y6 ≤ y6' →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ≤
        gamma4fgcy y1' y2' y3' y4' y5' y6' lmfun)
    : bank_TSKAJXYRIBCYXUsharp := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have key := hmono 2 2 2 2 2 2 y1 y2 y3 y4 y5 y6 g4sInBox_corner
    ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ h1 h2 h3 h4 h5 h6
  rw [gamma4_at_regular] at key
  exact key

/-! ## The `YOUOBF sharp v2` bank

The v2 box has `y1 ∈ [2hplus, √8]` and `y4 ∈ [2, 2hmin]`; on those wider
ranges `gamma4fgcy` is not monotone, so the reduction keeps `(y1, y4)`
fixed and carries the remaining two-variable inequality as `h2d`. -/

/-- Box predicate for the four monotone slots of the v2 bank. -/
def g4sInBox24 (y2 y3 y5 y6 : ℝ) : Prop :=
  2 ≤ y2 ∧ y2 ≤ 2.001 ∧ 2 ≤ y3 ∧ y3 ≤ 2.001 ∧
    2 ≤ y5 ∧ y5 ≤ 2.001 ∧ 2 ≤ y6 ∧ y6 ≤ 2.001

private theorem g4sInBox24_corner : g4sInBox24 2 2 2 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Route closure for `bank_TSKAJXYIYOUOBFsharpv2`.**  Two unproved slots:
`hmono` (coordinatewise monotonicity in `y2,y3,y5,y6`, numerically
`min ∂ = 0.1314`) and `h2d` (the `(y1,y4)` inequality at the remaining
coordinates `2`; numerically `min = 0`, attained exactly at `(√8, 2)`). -/
theorem bank_TSKAJXYIYOUOBFsharpv2_of_reduce
    (hmono : ∀ y1 y2 y3 y4 y5 y6 y2' y3' y5' y6' : ℝ,
      2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
      2 ≤ y4 → y4 ≤ 2 * hminus →
      g4sInBox24 y2 y3 y5 y6 → g4sInBox24 y2' y3' y5' y6' →
      y2 ≤ y2' → y3 ≤ y3' → y5 ≤ y5' → y6 ≤ y6' →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ≤
        gamma4fgcy y1 y2' y3' y4 y5' y6' lmfun)
    (h2d : ∀ y1 y4 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
      2 ≤ y4 → y4 ≤ 2 * hminus → 0 ≤ gamma4fgcy y1 2 2 y4 2 2 lmfun)
    : bank_TSKAJXYIYOUOBFsharpv2 := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have s0 : 0 ≤ gamma4fgcy y1 2 2 y4 2 2 lmfun := h2d y1 y4 h1 h1' h4 h4'
  have s1 : gamma4fgcy y1 2 2 y4 2 2 lmfun ≤
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun :=
    hmono y1 2 2 y4 2 2 y2 y3 y5 y6 h1 h1' h4 h4' g4sInBox24_corner
      ⟨h2, h2', h3, h3', h5, h5', h6, h6'⟩ h2 h3 h5 h6
  exact le_trans s0 s1

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## Partial-derivative polynomials of `deltaX`

`deltaX4`/`deltaX5` are the canonical SphereKit names for the x4/x5 slots;
SphereKit defers `delta_x6` and there is no canonical x1/x2/x3 name, so the
missing four partials live here (kept local to this kit). -/

/-- `∂deltaX/∂x1`. -/
def g4dDX1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -2 * x1 * x4 + x2 * x4 + x2 * x5 - x2 * x6 + x3 * x4 - x3 * x5 + x3 * x6
    - x4 ^ 2 + x4 * x5 + x4 * x6

/-- `∂deltaX/∂x2`. -/
def g4dDX2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 * x4 + x1 * x5 - x1 * x6 - 2 * x2 * x5 - x3 * x4 + x3 * x5 + x3 * x6
    + x4 * x5 - x5 ^ 2 + x5 * x6

/-- `∂deltaX/∂x3`. -/
def g4dDX3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 * x4 - x1 * x5 + x1 * x6 - x2 * x4 + x2 * x5 + x2 * x6 - 2 * x3 * x6
    + x4 * x6 + x5 * x6 - x6 ^ 2

/-- `∂deltaX/∂x6` (SphereKit defers `delta_x6`). -/
def g4dDX6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x5 - x3 ^ 2 + x3 * x4
    + x3 * x5 - 2 * x3 * x6 - x4 * x5

/-! ## The rationalisation identities

The first is HOL `OCBICBY.ups_x_delta_x`; the four slot companions are the
polynomial identities that turn the raw arctan-derivative numerator into the
`−2·x₁·Δⱼ/(A·ups)` forms. -/

/-- HOL `ups_x_delta_x`: `Δ₄² + 4·x₁·Δ = upsX x1 x3 x5 · upsX x1 x2 x6`. -/
theorem g4d_ups_delta (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4 x5 x6
      = upsX x1 x3 x5 * upsX x1 x2 x6 := by
  simp only [deltaX, deltaX4, upsX]
  ring

theorem g4d_delta_ident_x2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX2 x1 x2 x3 x4 x5 x6
      + upsX x1 x3 x5 * g4dDX3 x1 x2 x3 x4 x5 x6
      = 2 * deltaX x1 x2 x3 x4 x5 x6 * (x1 - x3 + x5) := by
  simp only [deltaX, deltaX4, g4dDX2, g4dDX3, upsX]
  ring

theorem g4d_delta_ident_x3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX3 x1 x2 x3 x4 x5 x6
      + upsX x1 x2 x6 * g4dDX2 x1 x2 x3 x4 x5 x6
      = 2 * deltaX x1 x2 x3 x4 x5 x6 * (x1 - x2 + x6) := by
  simp only [deltaX, deltaX4, g4dDX2, g4dDX3, upsX]
  ring

theorem g4d_delta_ident_x5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 * deltaX5 x1 x2 x3 x4 x5 x6
      + upsX x1 x2 x6 * g4dDX6 x1 x2 x3 x4 x5 x6
      = 2 * deltaX x1 x2 x3 x4 x5 x6 * (x1 + x2 - x6) := by
  simp only [deltaX, deltaX4, deltaX5, g4dDX6, upsX]
  ring

theorem g4d_delta_ident_x6 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX6 x1 x2 x3 x4 x5 x6
      + upsX x1 x3 x5 * deltaX5 x1 x2 x3 x4 x5 x6
      = 2 * deltaX x1 x2 x3 x4 x5 x6 * (x1 + x3 - x5) := by
  simp only [deltaX, deltaX4, deltaX5, g4dDX6, upsX]
  ring

/-! ## Elementary `HasDerivAt` atoms -/

/-- Derivative of an affine function. -/
private theorem hasDerivAt_affine (a b x : ℝ) :
    HasDerivAt (fun q : ℝ => a * q + b) a x := by
  have h : HasDerivAt (fun q : ℝ => a * q + b) (a * 1 + 0) x :=
    ((hasDerivAt_id x).const_mul a).add (hasDerivAt_const (x := x) (c := b))
  exact HasDerivAt.congr_deriv h (by norm_num)

/-! ### `deltaX` in each slot -/

private theorem hasDerivAt_deltaX_x1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX t x2 x3 x4 x5 x6) (g4dDX1 x1 x2 x3 x4 x5 x6) x1 := by
  have h := hasDerivAt_quad (-x4)
    (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6)
    (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6)
      - x2 * x3 * x4 - x4 * x5 * x6) x1
  have he : (fun t => deltaX t x2 x3 x4 x5 x6) = fun q => (-x4) * (q * q)
      + ((x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * q
        + (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6)
          - x2 * x3 * x4 - x4 * x5 * x6)) := by
    funext q; unfold deltaX; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by simp only [g4dDX1]; ring)

theorem g4d_hasDerivAt_deltaX_x2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX x1 t x3 x4 x5 x6) (g4dDX2 x1 x2 x3 x4 x5 x6) x2 := by
  have h := hasDerivAt_quad (-x5)
    (x1 * x4 + x1 * x5 + x3 * x5 + x4 * x5 - x5 ^ 2 + x5 * x6 + x3 * x6 - x3 * x4 - x1 * x6)
    (x1 * x4 * (-x1 + x3 - x4 + x5 + x6) + x3 * x6 * (x1 - x3 + x4 + x5 - x6)
      - x1 * x3 * x5 - x4 * x5 * x6) x2
  have he : (fun t => deltaX x1 t x3 x4 x5 x6) = fun q => (-x5) * (q * q)
      + ((x1 * x4 + x1 * x5 + x3 * x5 + x4 * x5 - x5 ^ 2 + x5 * x6 + x3 * x6 - x3 * x4 - x1 * x6) *
        q
        + (x1 * x4 * (-x1 + x3 - x4 + x5 + x6) + x3 * x6 * (x1 - x3 + x4 + x5 - x6)
          - x1 * x3 * x5 - x4 * x5 * x6)) := by
    funext q; unfold deltaX; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by simp only [g4dDX2]; ring)

theorem g4d_hasDerivAt_deltaX_x3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX x1 x2 t x4 x5 x6) (g4dDX3 x1 x2 x3 x4 x5 x6) x3 := by
  have h := hasDerivAt_quad (-x6)
    (x1 * x4 - x1 * x5 - x2 * x4 + x2 * x5 + x1 * x6 + x2 * x6 + x4 * x6 + x5 * x6 - x6 ^ 2)
    (x1 * x4 * (-x1 + x2 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x4 - x5 + x6)
      - x1 * x2 * x6 - x4 * x5 * x6) x3
  have he : (fun t => deltaX x1 x2 t x4 x5 x6) = fun q => (-x6) * (q * q)
      + ((x1 * x4 - x1 * x5 - x2 * x4 + x2 * x5 + x1 * x6 + x2 * x6 + x4 * x6 + x5 * x6 - x6 ^ 2) *
        q
        + (x1 * x4 * (-x1 + x2 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x4 - x5 + x6)
          - x1 * x2 * x6 - x4 * x5 * x6)) := by
    funext q; unfold deltaX; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by simp only [g4dDX3]; ring)

theorem g4d_hasDerivAt_deltaX_x4 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX x1 x2 x3 t x5 x6) (deltaX4 x1 x2 x3 x4 x5 x6) x4 := by
  have h := hasDerivAt_quad (-x1)
    (x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6))
    (x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6)
      - x1 * x3 * x5 - x1 * x2 * x6) x4
  have he : (fun t => deltaX x1 x2 x3 t x5 x6) = fun q => (-x1) * (q * q)
      + ((x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6)) * q
        + (x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6)
          - x1 * x3 * x5 - x1 * x2 * x6)) := by
    funext q; unfold deltaX; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by simp only [deltaX4]; ring)

theorem g4d_hasDerivAt_deltaX_x5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX x1 x2 x3 x4 t x6) (deltaX5 x1 x2 x3 x4 x5 x6) x5 := by
  have h := hasDerivAt_quad (-x2)
    (x1 * x4 + x1 * x2 - x2 ^ 2 + x2 * x3 + x2 * x4 + x2 * x6 + x3 * x6 - x1 * x3 - x4 * x6)
    (x1 * x4 * (-x1 + x2 + x3 - x4 + x6) + x3 * x6 * (x1 + x2 - x3 + x4 - x6)
      - x2 * x3 * x4 - x1 * x2 * x6) x5
  have he : (fun t => deltaX x1 x2 x3 x4 t x6) = fun q => (-x2) * (q * q)
      + ((x1 * x4 + x1 * x2 - x2 ^ 2 + x2 * x3 + x2 * x4 + x2 * x6 + x3 * x6 - x1 * x3 - x4 * x6) *
        q
        + (x1 * x4 * (-x1 + x2 + x3 - x4 + x6) + x3 * x6 * (x1 + x2 - x3 + x4 - x6)
          - x2 * x3 * x4 - x1 * x2 * x6)) := by
    funext q; unfold deltaX; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by simp only [deltaX5]; ring)

theorem g4d_hasDerivAt_deltaX_x6 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX x1 x2 x3 x4 x5 t) (g4dDX6 x1 x2 x3 x4 x5 x6) x6 := by
  have h := hasDerivAt_quad (-x3)
    (x1 * x4 + x2 * x5 + x1 * x3 + x2 * x3 - x3 ^ 2 + x3 * x4 + x3 * x5 - x1 * x2 - x4 * x5)
    (x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5)
      - x2 * x3 * x4 - x1 * x3 * x5) x6
  have he : (fun t => deltaX x1 x2 x3 x4 x5 t) = fun q => (-x3) * (q * q)
      + ((x1 * x4 + x2 * x5 + x1 * x3 + x2 * x3 - x3 ^ 2 + x3 * x4 + x3 * x5 - x1 * x2 - x4 * x5) *
        q
        + (x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5)
          - x2 * x3 * x4 - x1 * x3 * x5)) := by
    funext q; unfold deltaX; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by simp only [g4dDX6]; ring)

/-! ### `deltaX4` in each slot -/

private theorem hasDerivAt_deltaX4_x1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX4 t x2 x3 x4 x5 x6)
      (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) x1 := by
  have h := hasDerivAt_quad (-1) (x2 + x3 - 2 * x4 + x5 + x6)
    (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6) x1
  have he : (fun t => deltaX4 t x2 x3 x4 x5 x6) = fun q => (-1) * (q * q)
      + ((x2 + x3 - 2 * x4 + x5 + x6) * q + (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6)) := by
    funext q; unfold deltaX4; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by ring)

theorem g4d_hasDerivAt_deltaX4_x2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX4 x1 t x3 x4 x5 x6) (x1 - x3 + x5) x2 := by
  have h := hasDerivAt_affine (x1 - x3 + x5)
    (-x1 * x4 + x3 * x6 - x5 * x6 + x1 * (-x1 + x3 - x4 + x5 + x6)) x2
  have he : (fun t => deltaX4 x1 t x3 x4 x5 x6) = fun q => (x1 - x3 + x5) * q
      + (-x1 * x4 + x3 * x6 - x5 * x6 + x1 * (-x1 + x3 - x4 + x5 + x6)) := by
    funext q; unfold deltaX4; ring
  rw [he]; exact h

theorem g4d_hasDerivAt_deltaX4_x3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX4 x1 x2 t x4 x5 x6) (x1 - x2 + x6) x3 := by
  have h := hasDerivAt_affine (x1 - x2 + x6)
    (-x1 * x4 + x2 * x5 - x5 * x6 + x1 * (-x1 + x2 - x4 + x5 + x6)) x3
  have he : (fun t => deltaX4 x1 x2 t x4 x5 x6) = fun q => (x1 - x2 + x6) * q
      + (-x1 * x4 + x2 * x5 - x5 * x6 + x1 * (-x1 + x2 - x4 + x5 + x6)) := by
    funext q; unfold deltaX4; ring
  rw [he]; exact h

theorem g4d_hasDerivAt_deltaX4_x4 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX4 x1 x2 x3 t x5 x6) (-2 * x1) x4 := by
  have h := hasDerivAt_affine (-2 * x1)
    (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)) x4
  have he : (fun t => deltaX4 x1 x2 x3 t x5 x6) = fun q => (-2 * x1) * q
      + (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)) := by
    funext q; unfold deltaX4; ring
  rw [he]; exact h

theorem g4d_hasDerivAt_deltaX4_x5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX4 x1 x2 x3 x4 t x6) (x1 + x2 - x6) x5 := by
  have h := hasDerivAt_affine (x1 + x2 - x6)
    (-x2 * x3 - x1 * x4 + x3 * x6 + x1 * (-x1 + x2 + x3 - x4 + x6)) x5
  have he : (fun t => deltaX4 x1 x2 x3 x4 t x6) = fun q => (x1 + x2 - x6) * q
      + (-x2 * x3 - x1 * x4 + x3 * x6 + x1 * (-x1 + x2 + x3 - x4 + x6)) := by
    funext q; unfold deltaX4; ring
  rw [he]; exact h

theorem g4d_hasDerivAt_deltaX4_x6 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX4 x1 x2 x3 x4 x5 t) (x1 + x3 - x5) x6 := by
  have h := hasDerivAt_affine (x1 + x3 - x5)
    (-x2 * x3 - x1 * x4 + x2 * x5 + x1 * (-x1 + x2 + x3 - x4 + x5)) x6
  have he : (fun t => deltaX4 x1 x2 x3 x4 x5 t) = fun q => (x1 + x3 - x5) * q
      + (-x2 * x3 - x1 * x4 + x2 * x5 + x1 * (-x1 + x2 + x3 - x4 + x5)) := by
    funext q; unfold deltaX4; ring
  rw [he]; exact h

/-! ## `atn2` derivative on the right half-plane -/

private theorem atn2_of_neg {A B : ℝ} (hA : 0 < A) (hB : B < 0) :
    atn2 A B = -(Real.pi / 2) - Real.arctan (A / B) := by
  unfold atn2
  by_cases h1 : |B| < A
  · rw [ite_eq_left h1]
    have hBA : B / A < 0 := div_neg_of_neg_of_pos hB hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp [ne_of_lt hB]
    rw [hrec, Real.arctan_inv_of_neg hBA]
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < B
    · exact absurd h2 (not_lt.mpr hB.le)
    · rw [ite_eq_right h2]
      by_cases h3 : B < 0
      · rw [ite_eq_left h3]
      · exact absurd hB h3

private theorem atn2_of_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    atn2 A B = Real.pi / 2 - Real.arctan (A / B) := by
  unfold atn2
  by_cases h1 : |B| < A
  · rw [ite_eq_left h1]
    have hBA : 0 < B / A := div_pos hB hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp [ne_of_gt hB]
    rw [hrec, Real.arctan_inv_of_pos hBA]
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < B
    · rw [ite_eq_left h2]
    · exact absurd hB h2

/-- Derivative of `atn2 (A t) (B t)` for `A t > 0`, all `atn2` branches. -/
private theorem hasDerivAt_atn2 {A B : ℝ → ℝ} {A' B' t : ℝ}
    (hA : 0 < A t) (hA' : HasDerivAt A A' t) (hB' : HasDerivAt B B' t) :
    HasDerivAt (fun s => atn2 (A s) (B s))
      ((A t * B' - B t * A') / (A t ^ 2 + B t ^ 2)) t := by
  have hA2 : A t ^ 2 + B t ^ 2 ≠ 0 := by positivity
  rcases lt_trichotomy (B t) 0 with hneg | hzero | hpos
  · have hevA : ∀ᶠ s in 𝓝 t, 0 < A s :=
      hA'.continuousAt.eventually (isOpen_Ioi.mem_nhds hA)
    have hevB : ∀ᶠ s in 𝓝 t, B s < 0 :=
      hB'.continuousAt.eventually_lt continuousAt_const hneg
    have heq : (fun s => atn2 (A s) (B s)) =ᶠ[𝓝 t]
        (fun s => -(Real.pi / 2) - Real.arctan (A s / B s)) := by
      filter_upwards [hevA, hevB] with s hsA hsB
      exact atn2_of_neg hsA hsB
    have hdiv : HasDerivAt (fun s => A s / B s) ((A' * B t - A t * B') / (B t) ^ 2) t :=
      hA'.div hB' (ne_of_lt hneg)
    have hmain : HasDerivAt (fun s => -(Real.pi / 2) - Real.arctan (A s / B s))
        (0 - (1 / (1 + (A t / B t) ^ 2)) * ((A' * B t - A t * B') / (B t) ^ 2)) t :=
      (hasDerivAt_const (x := t) (c := -(Real.pi / 2))).sub hdiv.arctan
    refine (hmain.congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp [ne_of_lt hneg, hA2]
    ring
  · have hlt : |B t| < A t := by rw [hzero, abs_zero]; exact hA
    have hev : ∀ᶠ s in 𝓝 t, |B s| < A s :=
      (hB'.continuousAt.abs).eventually_lt hA'.continuousAt hlt
    have heq : (fun s => atn2 (A s) (B s)) =ᶠ[𝓝 t]
        (fun s => Real.arctan (B s / A s)) := by
      filter_upwards [hev] with s hs
      unfold atn2
      exact ite_eq_left hs
    have hdiv : HasDerivAt (fun s => B s / A s) ((B' * A t - B t * A') / (A t) ^ 2) t :=
      hB'.div hA' (ne_of_gt hA)
    have hmain : HasDerivAt (fun s => Real.arctan (B s / A s))
        ((1 / (1 + (B t / A t) ^ 2)) * ((B' * A t - B t * A') / (A t) ^ 2)) t :=
      hdiv.arctan
    refine (hmain.congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp [ne_of_gt hA, hA2]
  · have hevA : ∀ᶠ s in 𝓝 t, 0 < A s :=
      hA'.continuousAt.eventually (isOpen_Ioi.mem_nhds hA)
    have hevB : ∀ᶠ s in 𝓝 t, 0 < B s :=
      continuousAt_const.eventually_lt hB'.continuousAt hpos
    have heq : (fun s => atn2 (A s) (B s)) =ᶠ[𝓝 t]
        (fun s => Real.pi / 2 - Real.arctan (A s / B s)) := by
      filter_upwards [hevA, hevB] with s hsA hsB
      exact atn2_of_pos hsA hsB
    have hdiv : HasDerivAt (fun s => A s / B s) ((A' * B t - A t * B') / (B t) ^ 2) t :=
      hA'.div hB' (ne_of_gt hpos)
    have hmain : HasDerivAt (fun s => Real.pi / 2 - Real.arctan (A s / B s))
        (0 - (1 / (1 + (A t / B t) ^ 2)) * ((A' * B t - A t * B') / (B t) ^ 2)) t :=
      (hasDerivAt_const (x := t) (c := Real.pi / 2)).sub hdiv.arctan
    refine (hmain.congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp [ne_of_gt hpos, hA2]
    ring

/-! ## Derivative of `dihXf` in the slots with `x1` fixed (x2–x6) -/

theorem g4d_hasDerivAt_dihXf_aux {f g : ℝ → ℝ} {f' g' t x1 : ℝ}
    (hx1 : 0 < x1) (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hfpos : 0 < f t) :
    HasDerivAt (fun s => Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * f s)) (-(g s)))
      ((2 * x1 * g t * f' - 4 * x1 * f t * g')
        / (Real.sqrt (4 * x1 * f t) * (4 * x1 * f t + g t ^ 2))) t := by
  have hpos : 0 < 4 * x1 * f t := by positivity
  have hA : 0 < Real.sqrt (4 * x1 * f t) := Real.sqrt_pos.mpr hpos
  have hA' : HasDerivAt (fun s => Real.sqrt (4 * x1 * f s))
      (4 * x1 * f' / (2 * Real.sqrt (4 * x1 * f t))) t :=
    (hf.const_mul (4 * x1)).sqrt (ne_of_gt hpos)
  have hB' : HasDerivAt (fun s => -(g s)) (-g') t := hg.neg
  have h := (hasDerivAt_const (x := t) (c := Real.pi / 2)).add
    (hasDerivAt_atn2 hA hA' hB')
  refine h.congr_deriv ?_
  have hA2 : Real.sqrt (4 * x1 * f t) ^ 2 = 4 * x1 * f t := Real.sq_sqrt (le_of_lt hpos)
  have hA0 : Real.sqrt (4 * x1 * f t) ≠ 0 := ne_of_gt hA
  field_simp [hA0]
  rw [hA2]
  ring

/-! ## The `x1` partial derivative -/

/-- `∂dihXf/∂x1`, rationalised against `u₁₂₆·u₁₃₅`. -/
theorem dihXf_hasDerivAt_x1 (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    HasDerivAt (fun t => dihXf t x2 x3 x4 x5 x6)
      (2 * (deltaX4 x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6
          + x1 * deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX1 x1 x2 x3 x4 x5 x6
          - 2 * x1 * deltaX x1 x2 x3 x4 x5 x6
            * (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6))
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            * (upsX x1 x2 x6 * upsX x1 x3 x5))) x1 := by
  have hpos : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  have hA : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_pos.mpr hpos
  have hA' : HasDerivAt (fun t => Real.sqrt (4 * t * deltaX t x2 x3 x4 x5 x6))
      (4 * (deltaX x1 x2 x3 x4 x5 x6 + x1 * g4dDX1 x1 x2 x3 x4 x5 x6)
        / (2 * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))) x1 := by
    have hu : HasDerivAt (fun t : ℝ => 4 * t * deltaX t x2 x3 x4 x5 x6)
        (4 * (deltaX x1 x2 x3 x4 x5 x6 + x1 * g4dDX1 x1 x2 x3 x4 x5 x6)) x1 := by
      have h1 : HasDerivAt (fun t : ℝ => 4 * t) 4 x1 := by
        simpa using (hasDerivAt_id x1).const_mul 4
      have hm := h1.mul (hasDerivAt_deltaX_x1 x1 x2 x3 x4 x5 x6)
      have he : ((fun t : ℝ => 4 * t) * fun t => deltaX t x2 x3 x4 x5 x6)
          = fun t => 4 * t * deltaX t x2 x3 x4 x5 x6 := by
        funext t; simp only [Pi.mul_apply]
      rw [he] at hm
      exact hm.congr_deriv (by ring)
    exact hu.sqrt (ne_of_gt hpos)
  have hB' : HasDerivAt (fun t => -(deltaX4 t x2 x3 x4 x5 x6))
      (-(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6)) x1 :=
    (hasDerivAt_deltaX4_x1 x1 x2 x3 x4 x5 x6).neg
  have h := (hasDerivAt_const (x := x1) (c := Real.pi / 2)).add
    (hasDerivAt_atn2 hA hA' hB')
  have he : ((fun _ : ℝ => Real.pi / 2) + fun s =>
        atn2 (Real.sqrt (4 * s * deltaX s x2 x3 x4 x5 x6)) (-(deltaX4 s x2 x3 x4 x5 x6)))
      = fun t => Real.pi / 2 + atn2 (Real.sqrt (4 * t * deltaX t x2 x3 x4 x5 x6))
          (-(deltaX4 t x2 x3 x4 x5 x6)) := by
    funext t; rfl
  rw [he] at h
  have h' : HasDerivAt (fun t => dihXf t x2 x3 x4 x5 x6)
      ((Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * (-(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6))
          - (-(deltaX4 x1 x2 x3 x4 x5 x6))
            * (4 * (deltaX x1 x2 x3 x4 x5 x6 + x1 * g4dDX1 x1 x2 x3 x4 x5 x6)
              / (2 * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))))
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ^ 2
            + (-(deltaX4 x1 x2 x3 x4 x5 x6)) ^ 2)) x1 := by
    simpa only [dihXf, zero_add] using h
  refine h'.congr_deriv ?_
  have hA2 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ^ 2
      = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := Real.sq_sqrt (le_of_lt hpos)
  have hA0 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≠ 0 := ne_of_gt hA
  have hE' : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6
      + (-(deltaX4 x1 x2 x3 x4 x5 x6)) ^ 2
      = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [show (-(deltaX4 x1 x2 x3 x4 x5 x6)) ^ 2 = deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 by ring,
      add_comm, g4d_ups_delta, mul_comm]
  have hA2' : Real.sqrt (x1 * deltaX x1 x2 x3 x4 x5 x6 * 4) ^ 2
      = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
    rw [show x1 * deltaX x1 x2 x3 x4 x5 x6 * 4
      = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 by ring, hA2]
  rw [hA2, hE']
  field_simp [hA0]
  rw [hA2]
  ring

end Kepler.Text
end
