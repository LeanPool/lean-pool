/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Trig.SphereKit
public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4Deriv4
public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4Val
public import LeanPool.Kepler.Text.Local.DihedralBridge

public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion

public import LeanPool.Kepler.Nli.Certs.Slim.C549Bridge

/-!
# Taum Mono Bridge

Kepler.Nli.Kc.TaumMonoBridge — lane `lp-batchA-close-w1` (2026-12-09).

Shared public bridge for the LP117 Batch A combo atoms
(`p1` = 3296257235, `p2` = 8519146937, `case50` = 4652969746 1/2), consuming only
landed public assets (`Gamma4Deriv2.dihXf_hasDerivAt_x4/x5/x6`,
`LocalAuto22.derived_form_xrr_p22` / `delta_x_xrr_p22` / `delta_x4_dim_reduction_p22`
/ `xrr_bounds_2_p22`, `LocalAuto38.taum_sym2`, `LocalAuto19.taum_sym_cases2_p19`,
`C549StmtBridge.xBoxMem`), i.e. public twins of the `private`
`LocalAuto22.La22TaumMonoKit` block:

1. `taumComboTarget`: the x-space reorganized certificate target
   `(1+a)*t0 + t1 + t2 + (25/13)*const1*Σ(yᵢ-2)*(π/2+tᵢ) + ((1+a)/2 + cpi)*π - sol0 + b`
   (`tᵢ = arctan(-deltaX4ᵢ · (√xᵢ · 2 · √deltaX)⁻¹)`), and
   `taumComboTarget_eq_add`: at squared lengths it equals `taum + a*dihY + b + cpi*π`.
2. `pi_mul_const1 : Real.pi * const1 = sol0` (public twin of the private
   `la22_const1_eq` / `taugen_pi_mul_const1`).
3. `taum_eq_rhoDih` (twin of `la22_taum_eq`), `dihY_xrr_444` (twin of
   `la22_dihY_xrr`), `taumCombo_eq_xrr` (twin of `la22_taum_compose` + an `a·dihY` term).
4. `comboG_hasDerivAt` (twin of `la22_G_hasDerivAt`), `taumCombo_hasDerivAt_y4/_y5`
   (twins of `la22_taum_hasDerivAt` on the two base-edge slots) with
   deriv-positivity corollaries.
5. `dihY_swap23`, `taumCombo_wing`, `taum_rot` (wing/cyclic symmetry).
6. `mono_lt_of_deriv_pos` (MVT), `upsX_pos_box`, `deltaY_pos_box`, `rho_eq`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Kc

open Kepler.Text
open Filter
open scoped Topology


/-- `atn2` right-half-plane reduction: for `0 < A`, `atn2 A B = Real.arctan (B / A)`. -/
private theorem atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]
    ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]
    ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle
    linarith

/-! ## 0. Small public twins -/

/-- `π · const1 = sol0` (HOL `sol0_const`, `nonlinear_lemma.hl:232`). -/
theorem pi_mul_const1 : Real.pi * const1 = sol0 := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]
    norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      have e1 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / (2 * Real.sqrt 2) ^ 2 := by
        rw [one_div_pow]
      have e2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hsq2]; norm_num
      rw [e1, e2]
      norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]
        norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]
    field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]
    obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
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
  have hd222 : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
    rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]
    ring
  have hsol : solY 2 2 2 2 2 2 = 3 * Real.arccos (1 / 3) - Real.pi := by
    change dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi = _
    rw [hd222]
    ring
  have hs0 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  change Real.pi * (solY 2 2 2 2 2 2 / Real.pi) = sol0
  rw [hsol, hs0]
  field_simp

/-- `ρ y = 1 + (25/13)·const1·(y-2)` (truncated `rho` in pure-constant form). -/
theorem rho_eq (y : ℝ) : rho y = 1 + (25 / 13) * const1 * (y - 2) := by
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have h52 : (2 * h0 - 2 : ℝ) = 13 / 25 := by norm_num [h0]
  unfold rho
  rw [h52, ← pi_mul_const1]
  field_simp

/-! ## 1. The reorganized x-space certificate target -/

/-- The `t0` reorganized atan argument:
`-deltaX4 · (√x0 · 2 · √deltaX)⁻¹` (factored DAG of `lp-batchA-stage0-search-w1`). -/
noncomputable def comboTArg1 (x : Fin 6 → ℝ) : ℝ :=
  -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) *
    ((Real.sqrt (x 0) * 2 * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹)

/-- The `t1` reorganized atan argument (rotation 2). -/
noncomputable def comboTArg2 (x : Fin 6 → ℝ) : ℝ :=
  -(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) *
    ((Real.sqrt (x 1) * 2 * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹)

/-- The `t2` reorganized atan argument (rotation 3). -/
noncomputable def comboTArg3 (x : Fin 6 → ℝ) : ℝ :=
  -(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) *
    ((Real.sqrt (x 2) * 2 * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹)

/-- The reorganized certificate target for `taum + a·dihY + b + cpi·π` in x-space
(bit-exact semantics of `build_factored_taum_dag(a, b, c_pi)`,
`lp-batchA-stage0-search-w1/scripts/search_opt_and_num1.py`). -/
noncomputable def taumComboTarget (a b cpi : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  (1 + a) * Real.arctan (comboTArg1 x) +
  Real.arctan (comboTArg2 x) +
  Real.arctan (comboTArg3 x) +
  (25 / 13) * const1 *
    ((Real.sqrt (x 0) - 2) * (Real.pi / 2 + Real.arctan (comboTArg1 x)) +
    (Real.sqrt (x 1) - 2) * (Real.pi / 2 + Real.arctan (comboTArg2 x)) +
    (Real.sqrt (x 2) - 2) * (Real.pi / 2 + Real.arctan (comboTArg3 x))) +
  ((1 + a) / 2 + cpi) * Real.pi - sol0 + b

/-- `√(4·y²·Δ) = y·2·√Δ` for `y > 0`, `Δ > 0`. -/
private theorem sqrt4mul_sq2 {y Δ : ℝ} (hy : 0 < y) (_hΔ : 0 < Δ) :
    Real.sqrt ((4 : ℝ) * y ^ 2 * Δ) = y * 2 * Real.sqrt Δ := by
  have h4 : Real.sqrt ((4 : ℝ) * y ^ 2) = 2 * y := by
    rw [show (4 : ℝ) * y ^ 2 = (2 * y) * (2 * y) by ring]
    exact Real.sqrt_mul_self (by positivity)
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ (4 : ℝ) * y ^ 2 by positivity), h4]
  ring

/-- The reorganized target equals `taum + a·dihY + b + cpi·π` at squared lengths
(pure algebra over the landed `taumAtn`-level bridge). -/
theorem taumComboTarget_eq_add (a b cpi y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) :
    taumComboTarget a b cpi
        ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] =
      taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6 + b + cpi * Real.pi := by
  have hsq1 : Real.sqrt (y1 ^ 2) = y1 := Real.sqrt_sq (le_of_lt hy1)
  have hsq2 : Real.sqrt (y2 ^ 2) = y2 := Real.sqrt_sq (le_of_lt hy2)
  have hsq3 : Real.sqrt (y3 ^ 2) = y3 := Real.sqrt_sq (le_of_lt hy3)
  have hrot2 : deltaX (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2)
      = deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold deltaX; ring
  have hrot3 : deltaX (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) (y4 ^ 2) (y5 ^ 2)
      = deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold deltaX; ring
  have hd2 : 0 < deltaX (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2) := by
    rw [hrot2]; exact hd
  have hd3 : 0 < deltaX (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) (y4 ^ 2) (y5 ^ 2) := by
    rw [hrot3]; exact hd
  -- reorganized args == dihAtn-level args (as inverse-of-sqrt products)
  have harg1 : comboTArg1
      ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] =
      -(deltaX4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) *
        (Real.sqrt ((4 : ℝ) * y1 ^ 2 *
          deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))⁻¹ := by
    unfold comboTArg1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsq1, sqrt4mul_sq2 hy1 hd]
  have harg2 : comboTArg2
      ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] =
      -(deltaX4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2)) *
        (Real.sqrt ((4 : ℝ) * y2 ^ 2 *
          deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))⁻¹ := by
    unfold comboTArg2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsq2, sqrt4mul_sq2 hy2 hd]
  have harg3 : comboTArg3
      ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2] =
      -(deltaX4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) (y4 ^ 2) (y5 ^ 2)) *
        (Real.sqrt ((4 : ℝ) * y3 ^ 2 *
          deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))⁻¹ := by
    unfold comboTArg3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsq3, sqrt4mul_sq2 hy3 hd]
  -- dihY at squared lengths in terms of comboTArg1/2/3
  have hD1 : (0 : ℝ) < Real.sqrt ((4 : ℝ) * y1 ^ 2 *
      deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hD2 : (0 : ℝ) < Real.sqrt ((4 : ℝ) * y2 ^ 2 *
      deltaX (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hD3 : (0 : ℝ) < Real.sqrt ((4 : ℝ) * y3 ^ 2 *
      deltaX (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) (y4 ^ 2) (y5 ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hd1 : dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan (comboTArg1 ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2]) := by
    rw [harg1]
    unfold dihY dihXf
    rw [show y1 * y1 = y1 ^ 2 from (pow_two y1).symm,
      show y2 * y2 = y2 ^ 2 from (pow_two y2).symm,
      show y3 * y3 = y3 ^ 2 from (pow_two y3).symm,
      show y4 * y4 = y4 ^ 2 from (pow_two y4).symm,
      show y5 * y5 = y5 ^ 2 from (pow_two y5).symm,
      show y6 * y6 = y6 ^ 2 from (pow_two y6).symm,
      atn2_eq_arctan hD1]
    simp only [div_eq_mul_inv]
  have hd2 : dihY y2 y3 y1 y5 y6 y4 =
      Real.pi / 2 + Real.arctan (comboTArg2 ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2]) := by
    rw [harg2]
    unfold dihY dihXf
    rw [show y1 * y1 = y1 ^ 2 from (pow_two y1).symm,
      show y2 * y2 = y2 ^ 2 from (pow_two y2).symm,
      show y3 * y3 = y3 ^ 2 from (pow_two y3).symm,
      show y4 * y4 = y4 ^ 2 from (pow_two y4).symm,
      show y5 * y5 = y5 ^ 2 from (pow_two y5).symm,
      show y6 * y6 = y6 ^ 2 from (pow_two y6).symm,
      atn2_eq_arctan hD2, hrot2]
    simp only [div_eq_mul_inv]
  have hd3 : dihY y3 y1 y2 y6 y4 y5 =
      Real.pi / 2 + Real.arctan (comboTArg3 ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, y5 ^ 2, y6 ^ 2]) := by
    rw [harg3]
    unfold dihY dihXf
    rw [show y1 * y1 = y1 ^ 2 from (pow_two y1).symm,
      show y2 * y2 = y2 ^ 2 from (pow_two y2).symm,
      show y3 * y3 = y3 ^ 2 from (pow_two y3).symm,
      show y4 * y4 = y4 ^ 2 from (pow_two y4).symm,
      show y5 * y5 = y5 ^ 2 from (pow_two y5).symm,
      show y6 * y6 = y6 ^ 2 from (pow_two y6).symm,
      atn2_eq_arctan hD3, hrot3]
    simp only [div_eq_mul_inv]
  have hly : ∀ y : ℝ, ly y = ((63 : ℝ) / 25 - y) * ((25 : ℝ) / 13) := by
    intro y; unfold ly; ring
  have hsol0 : sol0 = Real.pi * const1 := pi_mul_const1.symm
  unfold taumComboTarget taum solY lnazim
  rw [hd1, hd2, hd3, hly y1, hly y2, hly y3, hsol0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq1, hsq2, hsq3]
  ring

/-! ## 2. rho-composition in `xrr` form -/

/-- Twin of `la22_taum_eq`: `taum = Σ ρ(yᵢ)·dihYᵢ − (π + sol0)`. -/
theorem taum_eq_rhoDih (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 =
      rho y1 * dihY y1 y2 y3 y4 y5 y6 +
        rho y2 * dihY y2 y3 y1 y5 y6 y4 +
        rho y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) := by
  have hc : const1 = sol0 / Real.pi := by
    rw [eq_div_iff Real.pi_ne_zero, mul_comm]
    exact pi_mul_const1
  have ht : (2 * h0 - 2 : ℝ) ≠ 0 := by norm_num [h0]
  have hly : ∀ y : ℝ, ly y = 1 - (y - 2) / (2 * h0 - 2) := by
    intro y
    have h252 : (2.52 - 2 : ℝ) = 2 * h0 - 2 := by norm_num [h0]
    change 1 + (y - 2) * (0 - 1) / (2.52 - 2) = 1 - (y - 2) / (2 * h0 - 2)
    rw [h252]
    ring
  change solY y1 y2 y3 y4 y5 y6 * (1 + const1) -
    const1 * (lnazim y1 y2 y3 y4 y5 y6 +
      lnazim y2 y3 y1 y5 y6 y4 + lnazim y3 y1 y2 y6 y4 y5) = _
  simp only [solY, lnazim, hc, hly, rho]
  field_simp [ht, Real.pi_ne_zero]
  ring

private theorem atn2_smul_pos {c a b : ℝ} (hc : 0 < c) :
    atn2 (c * a) (c * b) = atn2 a b := by
  have hcb : |c * b| = c * |b| := by rw [abs_mul, abs_of_pos hc]
  have hcond : |c * b| < c * a ↔ |b| < a := by
    rw [hcb]
    constructor
    · intro hh; exact lt_of_mul_lt_mul_left hh hc.le
    · intro hh; exact mul_lt_mul_of_pos_left hh hc
  have hcbne : b ≠ 0 → (c * b : ℝ) ≠ 0 := fun hh => mul_ne_zero (ne_of_gt hc) hh
  unfold atn2
  rcases lt_or_ge (abs b) a with h1 | h1
  · rw [ite_eq_left (hcond.mpr h1),
      ite_eq_left h1,
      show (c * b) / (c * a) = b / a from by field_simp]
  · rw [ite_eq_right (not_lt.mpr (by rw [hcb]; exact mul_le_mul_of_nonneg_left h1 hc.le)),
      ite_eq_right (not_lt.mpr h1)]
    rcases lt_trichotomy b 0 with h2 | h2 | h2
    · have hcbneg : c * b < 0 := by
        have ht := mul_lt_mul_of_pos_left h2 hc
        rwa [mul_zero] at ht
      rw [ite_eq_right (by linarith : ¬ (0 : ℝ) < c * b),
        ite_eq_right (by linarith : ¬ (0 : ℝ) < b),
        ite_eq_left hcbneg, ite_eq_left (by linarith : b < 0),
        show (c * a) / (c * b) = a / b from by field_simp [hcbne (ne_of_lt h2)]]
    · subst h2
      norm_num
    · rw [ite_eq_left (mul_pos hc h2), ite_eq_left h2,
        show (c * a) / (c * b) = a / b from by field_simp [hcbne (ne_of_gt h2)]]

/-- Twin of `la22_dihY_xrr`: `dihY y = dihXf 4 4 4 (xrr 234) (xrr 135) (xrr 126)`. -/
theorem dihY_xrr_444 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 =
      dihXf 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  have hy1' : y1 ≠ 0 := ne_of_gt hy1
  have hy2' : y2 ≠ 0 := ne_of_gt hy2
  have hy3' : y3 ≠ 0 := ne_of_gt hy3
  have hD := delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 hy1' hy2' hy3'
  have hD4raw := delta_x4_dim_reduction_p22 y1 y2 y3 y4 y5 y6 hy1' hy2' hy3'
  have hD4 : deltaX4 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
      = 16 * yOfX deltaX4 y1 y2 y3 y4 y5 y6 / (y1 * y1 * y2 * y3) := hD4raw
  unfold dihXf
  change Real.pi / 2 + atn2
      (Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6))
      (-(yOfX deltaX4 y1 y2 y3 y4 y5 y6)) =
    Real.pi / 2 + atn2
      (Real.sqrt (4 * 4 * deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)))
      (-(deltaX4 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)))
  rw [hD, hD4]
  congr 1
  have hk : (0 : ℝ) < 16 / (y1 * y1 * y2 * y3) := by positivity
  have hA : Real.sqrt (4 * 4 * (64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2))
      = (16 / (y1 * y1 * y2 * y3)) *
        Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
    have hsq : 4 * 4 * (64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2)
        = (16 / (y1 * y1 * y2 * y3)) ^ 2 *
          (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
      field_simp
      ring
    rw [hsq,
      Real.sqrt_mul (x := (16 / (y1 * y1 * y2 * y3)) ^ 2) (by positivity)
        (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6),
      Real.sqrt_sq hk.le]
  have hB : -(16 * yOfX deltaX4 y1 y2 y3 y4 y5 y6 / (y1 * y1 * y2 * y3))
      = (16 / (y1 * y1 * y2 * y3)) * (-(yOfX deltaX4 y1 y2 y3 y4 y5 y6)) := by
    ring
  rw [hA, hB, atn2_smul_pos hk]

private theorem deltaY_rot231564 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY deltaX
  ring

private theorem deltaY_rot312645 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY deltaX
  ring

/-- Twin of `la22_taum_compose` + an `a·dihY` term. -/
theorem taumCombo_eq_xrr (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6 =
      (rho y1 + a) * dihXf 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) +
      rho y2 * dihXf 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) +
      rho y3 * dihXf 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) -
        (Real.pi + sol0) := by
  have h1 := dihY_xrr_444 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    rw [deltaY_rot231564]; exact hd
  have h2 := dihY_xrr_444 y2 y3 y1 y5 y6 y4 hy2 hy3 hy1 hd2
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    rw [deltaY_rot312645]; exact hd
  have h3 := dihY_xrr_444 y3 y1 y2 y6 y4 y5 hy3 hy1 hy2 hd3
  rw [taum_eq_rhoDih, h1, h2, h3, xrr_sym_p22 y3 y1 y5, xrr_sym_p22 y2 y1 y6,
    xrr_sym_p22 y3 y2 y4]
  ring

/-! ## 3. Derivatives -/

/-- Twin of `la22_G_hasDerivAt`: the `dihXf 4 4 4` triple derivative with
`num1` numerator (consuming public `Gamma4Deriv2` derivatives). -/
theorem comboG_hasDerivAt (e1 e2 e3 x4 x5 x6 : ℝ)
    (h4 : 0 < x4) (h4' : x4 < 16) (hΔ : 0 < deltaX 4 4 4 x4 x5 x6) :
    HasDerivAt (fun q => e1 * dihXf 4 4 4 q x5 x6 + e2 * dihXf 4 4 4 x5 x6 q
        + e3 * dihXf 4 4 4 x6 q x5 - (1 + const1) * Real.pi)
      (num1 e1 e2 e3 x4 x5 x6 /
        (2 * x4 * (16 - x4) * Real.sqrt (deltaX 4 4 4 x4 x5 x6))) x4 := by
  have hcyc2 : deltaX 4 4 4 x5 x6 x4 = deltaX 4 4 4 x4 x5 x6 := by unfold deltaX; ring
  have hcyc3 : deltaX 4 4 4 x6 x4 x5 = deltaX 4 4 4 x4 x5 x6 := by unfold deltaX; ring
  have hΔ2 : 0 < deltaX 4 4 4 x5 x6 x4 := by rw [hcyc2]; exact hΔ
  have hΔ3 : 0 < deltaX 4 4 4 x6 x4 x5 := by rw [hcyc3]; exact hΔ
  have h1 := dihXf_hasDerivAt_x4 4 4 4 x4 x5 x6 (by norm_num) hΔ
  have h2 := dihXf_hasDerivAt_x6 4 4 4 x5 x6 x4 (by norm_num) hΔ2
  have h3 := dihXf_hasDerivAt_x5 4 4 4 x6 x4 x5 (by norm_num) hΔ3
  have h := (((h1.const_mul e1).add (h2.const_mul e2)).add (h3.const_mul e3)).sub
    (hasDerivAt_const (x := x4) ((1 + const1) * Real.pi))
  refine h.congr_deriv ?_
  rw [hcyc2, hcyc3]
  have hsq : ∀ D : ℝ, Real.sqrt (4 * 4 * D) = 4 * Real.sqrt D := by
    intro D
    rw [show (4 : ℝ) * 4 * D = 4^2 * D by ring,
        Real.sqrt_mul (x := (4 : ℝ)^2) (by norm_num) D, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have hu4 : upsX 4 4 x4 = x4 * (16 - x4) := by unfold upsX; ring
  rw [hu4]
  have hU4 : (0 : ℝ) < x4 * (16 - x4) := by nlinarith
  have h16 : (16 : ℝ) - x4 ≠ 0 := by nlinarith
  have hpoly : 4 * (e1 * (x4 * (16 - x4))
      - e2 * deltaX5 4 4 4 x5 x6 x4
      - e3 * g4dDX6 4 4 4 x6 x4 x5) = num1 e1 e2 e3 x4 x5 x6 := by
    unfold num1 deltaX5 g4dDX6
    ring
  field_simp [hU4.ne', h16, (Real.sqrt_pos.mpr hΔ).ne']
  linear_combination hpoly

private theorem deltaY_cont_slot4 (y1 y2 y3 y5 y6 : ℝ) :
    Continuous (fun q => deltaY y1 y2 y3 q y5 y6) := by
  unfold deltaY deltaX
  continuity

private theorem deltaY_cont_slot5 (y1 y2 y3 y4 y6 : ℝ) :
    Continuous (fun q => deltaY y1 y2 y3 y4 q y6) := by
  unfold deltaY deltaX
  continuity

private theorem pi_add_sol0 : Real.pi + sol0 = (1 + const1) * Real.pi := by
  rw [← pi_mul_const1]
  field_simp

/-- Twin of `la22_taum_hasDerivAt` + an `a·dihY` term: `y4`-slot derivative. -/
theorem taumCombo_hasDerivAt_y4 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt (fun q => taum y1 y2 y3 q y5 y6 + a * dihY y1 y2 y3 q y5 y6)
      ((num1 (rho y1 + a) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
        / (2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
           * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))))
        * (8 * y4 / (y2 * y3))) y4 := by
  have hx4 := (xrr_bounds_2_p22 y2 y3 y4 hy2 hy3 hy4).mp hu4
  have hΔ : 0 < deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2) (ne_of_gt hy3)]
    positivity
  have hG := comboG_hasDerivAt (rho y1 + a) (rho y2) (rho y3)
    (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) hx4.1 hx4.2 hΔ
  have hxrr : HasDerivAt (fun q => xrr y2 y3 q) (8 * y4 / (y2 * y3)) y4 :=
    ((derived_form_xrr_p22 y2 y3 y4) ⟨hy2, hy3⟩).hasDerivAt (by simp)
  have hcomp := hG.comp y4 hxrr
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 y4, 0 < deltaY y1 y2 y3 q y5 y6 :=
    (deltaY_cont_slot4 y1 y2 y3 y5 y6).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hd))
  filter_upwards [hev] with q hq
  rw [Function.comp_apply, ← pi_add_sol0]
  exact taumCombo_eq_xrr a y1 y2 y3 q y5 y6 hy1 hy2 hy3 hq

/-- `y5`-slot derivative (roles of the `xrr` triple cycled). -/
theorem taumCombo_hasDerivAt_y5 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun q => taum y1 y2 y3 y4 q y6 + a * dihY y1 y2 y3 y4 q y6)
      ((num1 (rho y2) (rho y3) (rho y1 + a) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)
        / (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
           * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4))))
        * (8 * y5 / (y1 * y3))) y5 := by
  have hcyc : deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)
      = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    unfold deltaX; ring
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have hΔ : 0 < deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
    rw [hcyc, delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2) (ne_of_gt hy3)]
    positivity
  have hG := comboG_hasDerivAt (rho y2) (rho y3) (rho y1 + a)
    (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) hx5.1 hx5.2 hΔ
  have hxrr : HasDerivAt (fun q => xrr y1 y3 q) (8 * y5 / (y1 * y3)) y5 :=
    ((derived_form_xrr_p22 y1 y3 y5) ⟨hy1, hy3⟩).hasDerivAt (by simp)
  have hcomp := hG.comp y5 hxrr
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 y5, 0 < deltaY y1 y2 y3 y4 q y6 :=
    (deltaY_cont_slot5 y1 y2 y3 y4 y6).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hd))
  filter_upwards [hev] with q hq
  rw [Function.comp_apply, ← pi_add_sol0]
  have hkey := taumCombo_eq_xrr a y1 y2 y3 y4 q y6 hy1 hy2 hy3 hq
  linear_combination hkey

/-- Derivative positivity in the `y4` slot. -/
theorem taumCombo_deriv_pos_y4 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hnum : 0 < num1 (rho y1 + a) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5)
      (xrr y1 y2 y6)) :
    0 < deriv (fun q => taum y1 y2 y3 q y5 y6 + a * dihY y1 y2 y3 q y5 y6) y4 := by
  have hhd := (taumCombo_hasDerivAt_y4 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hd hu4).deriv
  rw [hhd]
  have hx4 := (xrr_bounds_2_p22 y2 y3 y4 hy2 hy3 hy4).mp hu4
  have hΔ : 0 < deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2) (ne_of_gt hy3)]
    positivity
  have h16 : 0 < (16 : ℝ) - xrr y2 y3 y4 := by linarith [hx4.2]
  have hsqrt : 0 < Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) :=
    Real.sqrt_pos.mpr hΔ
  have hden : 0 < 2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
      * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) := by
    have hA : 0 < 2 * xrr y2 y3 y4 := by have := hx4.1; linarith
    exact mul_pos (mul_pos hA h16) hsqrt
  exact mul_pos (div_pos hnum hden)
    (div_pos (by nlinarith [hy4]) (mul_pos hy2 hy3))

/-- Derivative positivity in the `y5` slot. -/
theorem taumCombo_deriv_pos_y5 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hnum : 0 < num1 (rho y2) (rho y3) (rho y1 + a) (xrr y1 y3 y5) (xrr y1 y2 y6)
      (xrr y2 y3 y4)) :
    0 < deriv (fun q => taum y1 y2 y3 y4 q y6 + a * dihY y1 y2 y3 y4 q y6) y5 := by
  have hhd := (taumCombo_hasDerivAt_y5 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy5 hd hu5).deriv
  rw [hhd]
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have h16 : 0 < (16 : ℝ) - xrr y1 y3 y5 := by linarith [hx5.2]
  have hsqrt : 0 < Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)) := by
    have hcyc : deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)
        = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      unfold deltaX; ring
    rw [hcyc]
    exact Real.sqrt_pos.mpr (by
      rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2) (ne_of_gt hy3)]
      positivity)
  have hden : 0 < 2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)) := by
    have hA : 0 < 2 * xrr y1 y3 y5 := by have := hx5.1; linarith
    exact mul_pos (mul_pos hA h16) hsqrt
  exact mul_pos (div_pos hnum hden)
    (div_pos (by nlinarith [hy5]) (mul_pos hy1 hy3))

/-! ## 4. Symmetry -/

/-- `dihY` invariant under the simultaneous `(y2↔y3, y5↔y6)` swap. -/
theorem dihY_swap23 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a c b d f e := by
  have hd : deltaX (a * a) (c * c) (b * b) (d * d) (f * f) (e * e)
      = deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) := by
    unfold deltaX; ring
  have hd4 : deltaX4 (a * a) (c * c) (b * b) (d * d) (f * f) (e * e)
      = deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) := by
    unfold deltaX4; ring
  change Real.pi / 2 + atn2 _ _ = Real.pi / 2 + atn2 _ _
  rw [hd, hd4]

/-- `taum` cyclic rotation (from the landed `taum_sym_cases2_p19`). -/
theorem taum_rot (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y3 y1 y5 y6 y4 :=
  (taum_sym_cases2_p19 y2 y3 y1 y5 y6 y4).2.2.1

/-- Second cyclic rotation. -/
theorem taum_rot2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y3 y1 y2 y6 y4 y5 :=
  (taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6).2.2.1.symm

/-- The wing swap `(y2↔y3, y5↔y6)` invariance of the combo. -/
theorem taumCombo_wing (a y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6
      = taum y1 y3 y2 y4 y6 y5 + a * dihY y1 y3 y2 y4 y6 y5 := by
  rw [dihY_swap23, (taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6).2.1]

/-! ## 5. Box helpers and MVT -/

/-- MVT strict increase from positive derivative (twin of `la22_mvt_lt`). -/
theorem mono_lt_of_deriv_pos {F : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hcont : ContinuousOn F (Set.Icc p q))
    (hdiff : DifferentiableOn ℝ F (Set.Ioo p q))
    (hpos : ∀ c ∈ Set.Ioo p q, 0 < deriv F c) :
    F p < F q := by
  obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope F hpq hcont hdiff
  have hp := hpos c hc
  rw [hcder] at hp
  have hq : 0 < q - p := by linarith
  have hpos' : 0 < F q - F p := (div_pos_iff_of_pos_right hq).mp hp
  linarith

/-- `upsX (a²) (b²) (c²) > 0` on the y-box `[2, 2.52]³`. -/
theorem upsX_pos_box (a b c : ℝ) (ha : 2 ≤ a) (ha' : a ≤ 2.52)
    (hb : 2 ≤ b) (hb' : b ≤ 2.52) (hc : 2 ≤ c) (hc' : c ≤ 2.52) :
    0 < upsX (a * a) (b * b) (c * c) := by
  unfold upsX
  have hA : (4 : ℝ) ≤ a * a ∧ a * a ≤ (2.52 * 2.52 : ℝ) :=
    ⟨by nlinarith only [ha], by nlinarith only [ha, ha']⟩
  have hB : (4 : ℝ) ≤ b * b ∧ b * b ≤ (2.52 * 2.52 : ℝ) :=
    ⟨by nlinarith only [hb], by nlinarith only [hb, hb']⟩
  have hC : (4 : ℝ) ≤ c * c ∧ c * c ≤ (2.52 * 2.52 : ℝ) :=
    ⟨by nlinarith only [hc], by nlinarith only [hc, hc']⟩
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨hC1, hC2⟩ := hC
  have hex : -(a * a * (a * a)) - b * b * (b * b) - c * c * (c * c)
      + 2 * (a * a) * (c * c) + 2 * (a * a) * (b * b) + 2 * (b * b) * (c * c)
      = (c * c) * (2 * (a * a) + 2 * (b * b) - (c * c)) - (a * a - b * b) ^ 2 := by
    ring
  have hAB : (a * a - b * b) ^ 2 ≤ (2.3504 : ℝ) ^ 2 := by nlinarith only [hA1, hA2, hB1, hB2]
  have hS : (0 : ℝ) < 2 * (a * a) + 2 * (b * b) - (c * c) := by linarith only [hA1, hB1, hC2]
  have hPle : (4 : ℝ) * (2 * (a * a) + 2 * (b * b) - (c * c))
      ≤ (c * c) * (2 * (a * a) + 2 * (b * b) - (c * c)) :=
    mul_le_mul_of_nonneg_right hC1 hS.le
  rw [hex]
  linarith only [hAB, hPle, hA1, hB1, hC2]

/-- `deltaY > 0` on the y-box `[2, 2.52]^6` (via the landed `deltaX ≥ 128`). -/
theorem deltaY_pos_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 2.52) (b2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 2.52)
    (b3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 2.52) (b4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ 2.52)
    (b5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 2.52) (b6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have q1 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 6.3504 := ⟨by nlinarith only [b1.1], by nlinarith only
    [b1.1, b1.2]⟩
  have q2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 6.3504 := ⟨by nlinarith only [b2.1], by nlinarith only
    [b2.1, b2.2]⟩
  have q3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 6.3504 := ⟨by nlinarith only [b3.1], by nlinarith only
    [b3.1, b3.2]⟩
  have q4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 6.3504 := ⟨by nlinarith only [b4.1], by nlinarith only
    [b4.1, b4.2]⟩
  have q5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 6.3504 := ⟨by nlinarith only [b5.1], by nlinarith only
    [b5.1, b5.2]⟩
  have q6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 6.3504 := ⟨by nlinarith only [b6.1], by nlinarith only
    [b6.1, b6.2]⟩
  have hx := Kepler.Nli.Slim.C549Bridge.deltaX_ge_128
    (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    q1.1 q1.2 q2.1 q2.2 q3.1 q3.2 q4.1 q4.2 q5.1 q5.2 q6.1 q6.2
  unfold deltaY
  linarith only [hx]

end Kepler.Nli.Kc
