/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import LeanPool.FPPFluctuations.Lattice.CorMain.Scales

/-! Scale separation for the dyadic contact recurrence (pl:745–755). -/

@[expose] public section

open Filter
open scoped Topology

namespace FPPCurvature

/-- The parameter (b) in the planar contact recurrence. -/
noncomputable def contactIterB (a h : ℝ) : ℝ := Real.log h ^ (-a)

/-- The real majorant used in the contact-mass iteration. -/
noncomputable def contactIterMajorant (a D₀ h : ℝ) : ℝ :=
  Real.exp (D₀ * (contactIterB a h * h))

private theorem contactIter_eventually_log_rpow_le (a : ℝ) {p δ : ℝ}
    (hp : 0 < p) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in atTop, Real.log h ^ a ≤ δ * h ^ p := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hp).def hδ,
    eventually_ge_atTop (0 : ℝ)] with h hh h₀
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h₀ _)] at hh
  exact (le_abs_self _).trans hh

private theorem contactIter_eventually_sqrt_le {a : ℝ} :
    ∀ᶠ h : ℝ in atTop, Real.sqrt h ≤ contactIterB a h * h := by
  filter_upwards [contactIter_eventually_log_rpow_le a
    (show 0 < (1 / 2 : ℝ) by norm_num) one_pos, eventually_gt_atTop (1 : ℝ)] with h hh h₁
  have h₀ := zero_lt_one.trans h₁
  have hp := Real.rpow_pos_of_pos (Real.log_pos h₁) a
  rw [one_mul, ← Real.sqrt_eq_rpow] at hh
  rw [contactIterB, Real.rpow_neg (Real.log_pos h₁).le, ← div_eq_inv_mul]
  apply (le_div_iff₀ hp).2
  exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt h₀.le)

private theorem contactIter_eventually_size {a ξ C D : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hC : 2 ≤ C) (hξD : ξ * D ≤ 1 / 4) :
    ∀ᶠ h : ℝ in atTop, 0 < contactIterB a h ∧ contactIterB a h ≤ 1 ∧
      2 ≤ h ^ ξ ∧ 2 * C * (h ^ ξ / contactIterB a h) ^ D ≤ h := by
  have hC₀ : 0 < C := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop hξ).eventually_ge_atTop 2,
    contactIter_eventually_log_rpow_le (a * D) (show 0 < (1 / 4 : ℝ) by norm_num)
      (show 0 < (2 * C)⁻¹ by positivity)] with h hh hl hL hb
  have hh₀ := zero_lt_one.trans hh
  have hl₀ := zero_lt_one.trans_le hl
  refine ⟨Real.rpow_pos_of_pos hl₀ _, Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith),
    hL, ?_⟩
  have he : (h ^ ξ / contactIterB a h) ^ D = h ^ (ξ * D) * Real.log h ^ (a * D) := by
    rw [contactIterB, Real.rpow_neg hl₀.le, div_inv_eq_mul,
      Real.mul_rpow (Real.rpow_nonneg hh₀.le _) (Real.rpow_nonneg hl₀.le _),
      ← Real.rpow_mul hh₀.le, ← Real.rpow_mul hl₀.le]
  have hpow := Real.rpow_le_rpow_of_exponent_le hh.le hξD
  rw [he, ← mul_assoc, mul_comm (2 * C), mul_assoc]
  calc
    _ ≤ h ^ (1 / 4 : ℝ) * ((2 * C) * ((2 * C)⁻¹ * h ^ (1 / 4 : ℝ))) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity) (by positivity)
    _ = h ^ (1 / 2 : ℝ) := by
      rw [← mul_assoc (2 * C), mul_inv_cancel₀ (by positivity : 2 * C ≠ 0), one_mul,
        ← Real.rpow_add hh₀]
      norm_num
    _ ≤ h := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hh.le (show (1 / 2 : ℝ) ≤ 1 by norm_num)

private theorem contactIter_dyadic (v : ℝ) (hv : 0 ≤ v) :
    let j := ⌈v / Real.log 2⌉₊
    Real.exp v ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * Real.exp v := by
  let j := ⌈v / Real.log 2⌉₊
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  change Real.exp v ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * Real.exp v
  rw [he]
  refine ⟨Real.exp_le_exp.mpr ((div_le_iff₀ hlog).mp (Nat.le_ceil _)), ?_⟩
  have hceil := (Nat.ceil_lt_add_one (div_nonneg hv hlog.le)).le
  calc
    _ ≤ Real.exp (Real.log 2 + v) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (v / Real.log 2 + 1) * Real.log 2 := mul_le_mul_of_nonneg_right hceil hlog.le
        _ = _ := by rw [add_mul, div_mul_cancel₀ _ hlog.ne', one_mul, add_comm]
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem contactIter_ceil_le {C D b L h r : ℝ} (hC : 2 ≤ C) (hD : 1 ≤ D)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hL : 2 ≤ L) (hh : 1 ≤ h)
    (hsize : 2 * C * (L / b) ^ D ≤ h) (hr : h ^ 2 ≤ r) :
    C * (⌈L * h⌉₊ : ℝ) ≤ r := by
  have hC₀ : 0 ≤ C := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hLb : L ≤ L / b :=
    (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hL₀ hb₁)
  have hLD : L ≤ (L / b) ^ D := hLb.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L / b by linarith) hD)
  have hCL : 2 * C * L ≤ h :=
    (mul_le_mul_of_nonneg_left hLD (by positivity)).trans hsize
  have hCh : 2 * C ≤ h := (le_mul_of_one_le_right (by positivity) (by linarith)).trans hCL
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hL₀ hh₀)).le
  apply (mul_le_mul_of_nonneg_left hceil hC₀).trans (le_trans _ hr)
  nlinarith only [mul_le_mul_of_nonneg_right hCL hh₀,
    hCh, mul_le_mul_of_nonneg_left hh hh₀]

private theorem contactIter_first_le {C D₀ v r : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r)
    (hr : r ≤ 2 * Real.exp v) (hv : 128 * C ≤ Real.exp ((D₀ - 36 / 5) * v)) :
    C * r ^ 6 * Real.exp ((6 / 5 : ℝ) * v) ≤ Real.exp (D₀ * v) / 2 := by
  calc
    _ ≤ C * (2 * Real.exp v) ^ 6 * Real.exp ((6 / 5 : ℝ) * v) := by gcongr
    _ = (128 * C) * Real.exp ((36 / 5 : ℝ) * v) / 2 := by
      have he : Real.exp v ^ 6 * Real.exp ((6 / 5 : ℝ) * v) =
          Real.exp ((36 / 5 : ℝ) * v) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_pow, ← he]
      ring
    _ ≤ Real.exp ((D₀ - 36 / 5) * v) * Real.exp ((36 / 5 : ℝ) * v) / 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _))
        (by norm_num)
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private theorem contactIter_eventually_separation {a ξ C D δ : ℝ}
    (ha : 0 < a) (hC : 2 ≤ C) (hξD : ξ * D ≤ a / 4) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in atTop, ∀ r ≥ Real.exp (contactIterB a h * h),
      contactIterB a (C * r) * (h ^ ξ) ^ D ≤ δ := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), contactIter_eventually_sqrt_le (a := a),
    (tendsto_rpow_atTop (show 0 < a / 4 by positivity)).eventually_ge_atTop δ⁻¹]
    with h hh hbh hbig
  intro r hr
  have hh₀ := zero_lt_one.trans hh
  have hr₀ := (Real.exp_pos _).trans_le hr
  have hCr : r ≤ C * r := le_mul_of_one_le_left hr₀.le (by linarith)
  have hlog : Real.sqrt h ≤ Real.log (C * r) :=
    hbh.trans ((Real.le_log_iff_exp_le (hr₀.trans_le hCr)).mpr (hr.trans hCr))
  rw [contactIterB, ← Real.rpow_mul hh₀.le]
  calc
    _ ≤ Real.sqrt h ^ (-a) * h ^ (a / 4) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hh₀) hlog (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hh.le hξD) (by positivity) (by positivity)
    _ = (h ^ (a / 4))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh₀.le, ← Real.rpow_add hh₀, ← Real.rpow_neg hh₀.le]
      congr 1
      ring
    _ ≤ δ := by
      have hpositive : 0 < h ^ (a / 4) := Real.rpow_pos_of_pos hh₀ _
      simpa only [inv_inv] using (inv_le_inv₀ hpositive (inv_pos.mpr hδ)).mpr hbig

private theorem contactIter_eventually_kernel {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ r : ℝ in atTop, C * Real.exp (-(c / 2 * Real.sqrt r)) ≤ r⁻¹ := by
  have hsmall := (isLittleO_pow_exp_pos_mul_atTop 2
    (show 0 < c / 2 by positivity)).def (inv_pos.mpr hC)
  filter_upwards [Real.tendsto_sqrt_atTop.eventually hsmall, eventually_gt_atTop (0 : ℝ)]
    with r hr hr₀
  change ‖Real.sqrt r ^ 2‖ ≤ C⁻¹ * ‖Real.exp (c / 2 * Real.sqrt r)‖ at hr
  rw [Real.sq_sqrt hr₀.le, Real.norm_of_nonneg hr₀.le,
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hr
  have hCr : C * r ≤ Real.exp (c / 2 * Real.sqrt r) := by
    simpa only [div_eq_inv_mul, mul_comm r C] using (le_div_iff₀ hC).mp
      (show r ≤ Real.exp (c / 2 * Real.sqrt r) / C by rwa [div_eq_inv_mul])
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hr₀).2 (by simpa only [mul_comm] using hCr)

private theorem contactIter_kernel_mul_le {a D₀ C c L r : ℝ}
    (hD₀ : 0 < D₀) (hC : 0 < C) (hc : 0 < c) (hL : 0 < L)
    (hr : 0 < r) (hLr : L ≤ Real.sqrt r)
    (hsep : contactIterB a (C * r) * L ≤ c / (2 * D₀ * C)) :
    C * Real.exp (-(c * r / L)) * contactIterMajorant a D₀ (C * r) ≤
      C * Real.exp (-(c / 2 * Real.sqrt r)) := by
  have hsep' := (le_div_iff₀ (show 0 < 2 * D₀ * C by positivity)).mp hsep
  have hmajor : D₀ * (contactIterB a (C * r) * (C * r)) ≤ c / 2 * (r / L) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsep' hr.le]
  have hroot : Real.sqrt r ≤ r / L := (le_div_iff₀ hL).2 (by
    calc
      _ ≤ Real.sqrt r * Real.sqrt r := mul_le_mul_of_nonneg_left hLr (Real.sqrt_nonneg _)
      _ = r := Real.mul_self_sqrt hr.le)
  rw [mul_assoc, contactIterMajorant, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  rw [mul_div_assoc c]
  linarith only [hmajor, mul_le_mul_of_nonneg_left hroot (show 0 ≤ c / 2 by positivity)]

/-- A common cutoff for the deterministic estimates used by the contact recurrence. -/
theorem contactIter_eventually_dyadic_bounds {a ξ C D c D₀ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hC : 2 ≤ C) (hD : 1 ≤ D) (hc : 0 < c)
    (hD₀ : 36 / 5 < D₀) (hξD : ξ * D ≤ 1 / 4) (hξDa : ξ * D ≤ a / 4) :
    ∀ᶠ h : ℝ in atTop,
      let b := contactIterB a h
      let L := h ^ ξ
      let j := ⌈b * h / Real.log 2⌉₊
      let R := (2 : ℝ) ^ j
      0 < b ∧ b ≤ 1 ∧ 2 ≤ L ∧ C * (L / b) ^ D ≤ h ∧ C * (⌈L * h⌉₊ : ℝ) ≤ R ∧
      C * R ^ 6 * Real.exp ((6 / 5 : ℝ) * b * h) ≤ contactIterMajorant a D₀ h / 2 ∧
      ∀ r ≥ R, h ≤ r ∧
        C * Real.exp (-(c * r / L ^ D)) * contactIterMajorant a D₀ (C * r) ≤ r⁻¹ ∧
        C * Real.exp (-(c * r)) * contactIterMajorant a D₀ (C * r) ≤ r⁻¹ := by
  have hD₀' : 0 < D₀ := by linarith
  have hC₀ : 0 < C := by linarith
  have hδ : 0 < c / (2 * D₀ * C) := by positivity
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (contactIter_eventually_kernel hc hC₀)
  have hlarge := Real.tendsto_sqrt_atTop.eventually_ge_atTop
    (Real.log (128 * C) / (D₀ - 36 / 5))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop r₀,
    contactIter_eventually_size ha hξ hC hξD, contactIter_eventually_sqrt_le (a := a),
    FPPLattice.cor_main_eventually_log_le_mul_sqrt (show 0 < (1 / 2 : ℝ) by norm_num),
    contactIter_eventually_separation ha hC hξDa hδ, hlarge] with h hh hh₀ hs hbh hlog hsep hlarge
  obtain ⟨hb, hb₁, hL, hsize⟩ := hs
  let b := contactIterB a h
  let L := h ^ ξ
  let j := ⌈b * h / Real.log 2⌉₊
  let R := (2 : ℝ) ^ j
  have hv : 0 ≤ b * h := mul_nonneg hb.le (zero_le_one.trans hh)
  obtain ⟨hRlo, hRhi⟩ := contactIter_dyadic (b * h) hv
  change Real.exp (b * h) ≤ R at hRlo
  change R ≤ 2 * Real.exp (b * h) at hRhi
  have hhpos := zero_lt_one.trans_le hh
  have hR : h ^ 2 ≤ R := by
    calc
      _ = Real.exp ((2 : ℕ) * Real.log h) := by rw [Real.exp_natCast_mul, Real.exp_log hhpos]
      _ ≤ _ := (Real.exp_le_exp.mpr (by push_cast; linarith only [hlog, hbh])).trans hRlo
  have hbudget : C * (L / b) ^ D ≤ h := by
    have hn : 0 ≤ C * (L / b) ^ D := by positivity
    linarith only [hsize, hn]
  have hexp : 128 * C ≤ Real.exp ((D₀ - 36 / 5) * (b * h)) := by
    apply (Real.log_le_iff_le_exp (by positivity)).1
    have hx := (div_le_iff₀ (sub_pos.mpr hD₀)).1 (hlarge.trans hbh)
    simpa only [mul_comm] using hx
  have hfirst : C * R ^ 6 * Real.exp ((6 / 5 : ℝ) * b * h) ≤
      contactIterMajorant a D₀ h / 2 := by
    rw [show (6 / 5 : ℝ) * b * h = (6 / 5 : ℝ) * (b * h) by ring]
    exact contactIter_first_le hC₀.le (by positivity) hRhi hexp
  refine ⟨hb, hb₁, hL, hbudget, contactIter_ceil_le hC hD hb hb₁ hL hh hsize hR, hfirst, ?_⟩
  intro r hr
  have hhr : h ≤ r := (by nlinarith only
    [mul_le_mul_of_nonneg_right hh hhpos.le] : h ≤ h ^ 2).trans (hR.trans hr)
  have hrpos := hhpos.trans_le hhr
  have hLsmall : L ^ D ≤ Real.sqrt r := by
    calc
      _ = h ^ (ξ * D) := (Real.rpow_mul hhpos.le _ _).symm
      _ ≤ h ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh hξD
      _ ≤ Real.sqrt h := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
      _ ≤ _ := Real.sqrt_le_sqrt hhr
  have hsingle := (contactIter_kernel_mul_le hD₀' hC₀ hc (by positivity) hrpos hLsmall
    (hsep r (hRlo.trans hr))).trans (hr₀ r (hh₀.trans hhr))
  have hLone : 1 ≤ L ^ D := Real.one_le_rpow (by linarith) (by linarith)
  refine ⟨hhr, hsingle, le_trans ?_ hsingle⟩
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hC₀.le
  exact Real.exp_le_exp.mpr (neg_le_neg (div_le_self (by positivity) hLone))

/-- The majorant eventually dominates the strip-dependent cubic proxy. -/
theorem contactIter_eventually_poly_le {a D₀ : ℝ} (hD₀ : 36 / 5 < D₀) :
    ∀ᶠ h : ℝ in atTop, (1 + h) ^ 3 ≤ contactIterMajorant a D₀ h := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), contactIter_eventually_sqrt_le (a := a),
    FPPLattice.cor_main_eventually_log_le_mul_sqrt one_pos] with h hh hbh hlog
  have hh₀ := zero_lt_one.trans_le hh
  have hlog' : Real.log (1 + h) ≤ Real.log 2 + Real.log h := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hh₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hroot : 1 ≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt hh
  have hv : 0 ≤ contactIterB a h * h := (zero_le_one.trans hroot).trans hbh
  unfold contactIterMajorant
  apply (Real.log_le_iff_le_exp (show 0 < (1 + h) ^ 3 by positivity)).1
  rw [Real.log_pow]
  push_cast
  nlinarith only [hlog', hroot, hbh, hlog, hv,
    mul_nonneg (show 0 ≤ D₀ - 6 by linarith) hv,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end FPPCurvature
