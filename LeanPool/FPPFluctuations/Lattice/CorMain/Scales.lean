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

/-! Scale separation for the contact recurrence in corridors.tex, lines 497–518. -/

@[expose] public section

open Filter
open scoped Topology

namespace FPPLattice

/-- Inverse power of the iterated logarithm used as a parameter in the contact bound. -/
noncomputable def corMainB (θ h : ℝ) : ℝ := (Real.log (Real.log h)) ^ (-θ)

/-- Length scale obtained by exponentiating an inverse power of the contact parameter. -/
noncomputable def corMainL (p θ h : ℝ) : ℝ := Real.exp (corMainB θ h ^ (-p))

/-- Exponential majorant at the chosen contact parameter and scale `h`. -/
noncomputable def corMainMajorant (θ h : ℝ) : ℝ := Real.exp (10 * (corMainB θ h * h))

theorem cor_main_tendsto_b {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (corMainB θ) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hθ).comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

private theorem cor_main_eventually_mul_le_exp {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K * x ≤ Real.exp x := by
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop 1 (show 0 < (1 : ℝ) by norm_num)).def
    (inv_pos.mpr hK), eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  rw [pow_one, one_mul, Real.norm_of_nonneg hx₀, Real.norm_of_nonneg (Real.exp_nonneg _),
    ← div_eq_inv_mul] at hx
  simpa only [mul_comm] using (le_div_iff₀ hK).mp hx

theorem cor_main_eventually_log_le_mul_sqrt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ a * Real.sqrt x := by
  filter_upwards [(isLittleO_log_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).def ha,
    eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx₀ _), ← Real.sqrt_eq_rpow] at hx
  exact (le_abs_self _).trans hx

private theorem cor_main_log_scales {p θ h : ℝ} (hp : 1 < p) (hθ : θ = (4 * p)⁻¹)
    (hx : 1 ≤ Real.log (Real.log h)) :
    let x := Real.log (Real.log h)
    0 < corMainB θ h ∧ corMainB θ h ≤ 1 ∧
      Real.log (corMainB θ h) = -θ * Real.log x ∧
      corMainL p θ h = Real.exp (x ^ (1 / 4 : ℝ)) := by
  let x := Real.log (Real.log h)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  change 0 < x ^ (-θ) ∧ x ^ (-θ) ≤ 1 ∧ Real.log (x ^ (-θ)) = -θ * Real.log x ∧
    Real.exp ((x ^ (-θ)) ^ (-p)) = Real.exp (x ^ (1 / 4 : ℝ))
  refine ⟨Real.rpow_pos_of_pos hx₀ _, ?_, Real.log_rpow hx₀ _, ?_⟩
  · rw [← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx (neg_nonpos.mpr hθ₀.le)
  · rw [← Real.rpow_mul hx₀.le]
    congr 2
    rw [hθ]
    field_simp

theorem cor_main_eventually_scales {p θ C D : ℝ} (hp : 1 < p) (hθ : θ = (4 * p)⁻¹)
    (hC : 2 ≤ C) (hD : 1 ≤ D) :
    ∀ᶠ h : ℝ in atTop,
      1 ≤ h ∧ 0 < corMainB θ h ∧ corMainB θ h ≤ 1 ∧ 2 ≤ corMainL p θ h ∧
      2 * C * (corMainL p θ h / corMainB θ h) ^ D ≤ h ∧
      (corMainL p θ h) ^ D ≤ Real.sqrt h ∧ Real.sqrt h ≤ corMainB θ h * h ∧
      2 * Real.log h ≤ corMainB θ h * h := by
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hC₀ : 0 < C := by linarith
  let K := 2 * (|Real.log (2 * C)| + D + D * θ + θ + 1)
  have hK : 0 < K := by
    have := mul_pos (zero_lt_one.trans_le hD) (show 0 < 1 + θ by positivity)
    dsimp [K]
    linarith [abs_nonneg (Real.log (2 * C))]
  have hxTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ), hxTop.eventually_ge_atTop 1,
    hxTop.eventually (cor_main_eventually_mul_le_exp hK),
    cor_main_eventually_log_le_mul_sqrt (show 0 < (1 / 2 : ℝ) by norm_num)] with h hh hx hKx hlogh
  let x := Real.log (Real.log h)
  let b := corMainB θ h
  let L := corMainL p θ h
  have hh₀ : 0 < h := by linarith
  have hlh : 0 < Real.log h := Real.log_pos (by linarith)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  change 1 ≤ x at hx
  change K * x ≤ Real.exp (Real.log (Real.log h)) at hKx
  have hKx' : K * x ≤ Real.log h := by rwa [Real.exp_log hlh] at hKx
  obtain ⟨hb, hb1, hlogb, hL⟩ := cor_main_log_scales hp hθ hx
  change Real.log b = -θ * Real.log x at hlogb
  change L = Real.exp (x ^ (1 / 4 : ℝ)) at hL
  have hxp : x ^ (1 / 4 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx₀).trans (sub_le_self _ zero_le_one)
  have hL2 : 2 ≤ L := by
    rw [show L = Real.exp (x ^ (1 / 4 : ℝ)) from hL]
    exact (by have he := Real.add_one_le_exp (1 : ℝ); linarith : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (Real.one_le_rpow hx (by norm_num)))
  have hL₀ : 0 < L := by linarith
  have hlogL : Real.log L = x ^ (1 / 4 : ℝ) := by rw [hL, Real.log_exp]
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDθ : 0 ≤ D * θ := mul_nonneg hD₀ hθ₀.le
  have hconst : Real.log (2 * C) ≤ |Real.log (2 * C)| * x :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hx)
  have hbudget : 2 * C * (L / b) ^ D ≤ h := by
    have hpos : 0 < 2 * C * (L / b) ^ D := by positivity
    apply (Real.log_le_log_iff hpos hh₀).mp
    rw [Real.log_mul (by positivity : 2 * C ≠ 0) (by positivity : (L / b) ^ D ≠ 0),
      Real.log_rpow (div_pos hL₀ hb), Real.log_div hL₀.ne' hb.ne', hlogL, hlogb]
    dsimp only [K] at hKx'
    nlinarith only [hKx', hconst, mul_le_mul_of_nonneg_left hxp hD₀,
      mul_le_mul_of_nonneg_left hlogx hDθ, mul_nonneg (abs_nonneg (Real.log (2 * C))) hx₀.le,
      mul_nonneg hθ₀.le hx₀.le, mul_nonneg hD₀ hx₀.le, mul_nonneg hDθ hx₀.le, hx]
  have hLsmall : L ^ D ≤ Real.sqrt h := by
    rw [Real.sqrt_eq_rpow]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hL₀ _) (Real.rpow_pos_of_pos hh₀ _)).mp
    rw [Real.log_rpow hL₀, Real.log_rpow hh₀, hlogL]
    dsimp only [K] at hKx'
    nlinarith only [hKx', mul_le_mul_of_nonneg_left hxp hD₀,
      mul_nonneg (abs_nonneg (Real.log (2 * C))) hx₀.le, mul_nonneg hDθ hx₀.le,
      mul_nonneg hθ₀.le hx₀.le, hx]
  have hbhu : Real.sqrt h ≤ b * h := by
    rw [Real.sqrt_eq_rpow]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hh₀ _) (mul_pos hb hh₀)).mp
    rw [Real.log_rpow hh₀, Real.log_mul hb.ne' hh₀.ne', hlogb]
    dsimp only [K] at hKx'
    nlinarith only [hKx', mul_le_mul_of_nonneg_left hlogx hθ₀.le,
      mul_nonneg (abs_nonneg (Real.log (2 * C))) hx₀.le, mul_nonneg hDθ hx₀.le,
      mul_nonneg hD₀ hx₀.le, hx]
  exact ⟨by linarith, hb, hb1, hL2, hbudget, hLsmall, hbhu, by linarith⟩

private theorem cor_main_eventually_sqrt_budget {D θ : ℝ} (hD : 1 ≤ D) (hθ : 0 < θ)
    (q : ℝ) : ∀ᶠ x : ℝ in atTop, D * x ^ (1 / 4 : ℝ) + q ≤ θ / 2 * x := by
  have ha : 0 < θ / (4 * D) := by positivity
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ (-(3 / 4 : ℝ)) < θ / (4 * D) :=
    (tendsto_rpow_neg_atTop (show 0 < (3 / 4 : ℝ) by norm_num)).eventually (gt_mem_nhds ha)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (q / (θ / 4))] with x hx hx1 hq
  have hx₀ : 0 < x := zero_lt_one.trans_le hx1
  have hx' : x ^ (1 / 4 : ℝ) ≤ θ / (4 * D) * x := by
    have he : x ^ (1 / 4 : ℝ) = x ^ (-(3 / 4 : ℝ)) * x := by
      calc
        _ = x ^ (-(3 / 4 : ℝ) + 1) := by norm_num
        _ = _ := by rw [Real.rpow_add hx₀, Real.rpow_one]
    rw [he]
    exact mul_le_mul_of_nonneg_right hx.le hx₀.le
  have hd' := mul_le_mul_of_nonneg_left hx' (show 0 ≤ D by linarith)
  have he : D * (θ / (4 * D) * x) = θ / 4 * x := by
    have : D ≠ 0 := by linarith
    field_simp
  rw [he] at hd'
  have hq' := (div_le_iff₀ (show 0 < θ / 4 by positivity)).mp hq
  linarith

theorem cor_main_eventually_separation {p θ C D δ : ℝ} (hp : 1 < p) (hθ : θ = (4 * p)⁻¹)
    (hC : 2 ≤ C) (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in atTop, ∀ r ≥ Real.exp (corMainB θ h * h),
      corMainB θ (C * r) * (corMainL p θ h) ^ D ≤ δ := by
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hxTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [cor_main_eventually_scales hp hθ hC hD, eventually_ge_atTop (2 : ℝ),
    hxTop.eventually_ge_atTop (max 1 (2 * Real.log 2)),
    hxTop.eventually (cor_main_eventually_sqrt_budget hD hθ₀ (-Real.log δ))]
      with h hs hh hx hu
  intro r hr
  let x := Real.log (Real.log h)
  let b := corMainB θ h
  let L := corMainL p θ h
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 * Real.log 2 ≤ x := (le_max_right _ _).trans hx
  have hh₀ : 0 < h := by linarith
  have hlh : 0 < Real.log h := Real.log_pos (by linarith)
  obtain ⟨hb, _, _, hL⟩ := cor_main_log_scales hp hθ hx1
  change L = Real.exp (x ^ (1 / 4 : ℝ)) at hL
  change D * x ^ (1 / 4 : ℝ) + -Real.log δ ≤ θ / 2 * x at hu
  have hr₀ : 0 < r := (Real.exp_pos _).trans_le hr
  have hCr : r ≤ C * r := le_mul_of_one_le_left hr₀.le (by linarith)
  have hlog : b * h ≤ Real.log (C * r) :=
    (Real.le_log_iff_exp_le (hr₀.trans_le hCr)).mpr (hr.trans hCr)
  have hlog' : Real.log h / 2 ≤ Real.log (Real.log (C * r)) := by
    apply (Real.le_log_iff_exp_le ((mul_pos hb hh₀).trans_le hlog)).mpr
    rw [div_eq_mul_inv, Real.exp_mul, Real.exp_log hh₀, ← one_div, ← Real.sqrt_eq_rpow]
    exact hs.2.2.2.2.2.2.1.trans hlog
  have he : Real.exp (x / 2) ≤ Real.log h / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hlh]
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbCr : corMainB θ (C * r) ≤ Real.exp (-(θ / 2 * x)) := by
    unfold corMainB
    calc
      _ ≤ Real.exp (x / 2) ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (he.trans hlog') (neg_nonpos.mpr hθ₀.le)
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  calc
    _ ≤ Real.exp (-(θ / 2 * x)) * L ^ D :=
      mul_le_mul_of_nonneg_right hbCr (Real.rpow_nonneg (by rw [hL]; positivity) _)
    _ = Real.exp (D * x ^ (1 / 4 : ℝ) - θ / 2 * x) := by
      rw [hL, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ δ := (Real.le_log_iff_exp_le hδ).mp (by linarith)

theorem cor_main_exists_dyadic (x : ℝ) (hx : 1 ≤ x) :
    ∃ j : ℕ, x ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < 2 * x := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hx (show (1 : ℝ) < 2 by norm_num)
  rcases eq_or_lt_of_le hj with he | hlt
  · exact ⟨j, he.ge, by linarith [zero_lt_one.trans_le hx]⟩
  · refine ⟨j + 1, hj'.le, ?_⟩
    rw [pow_succ]
    linarith

theorem cor_main_eventually_poly_le_majorant {p θ : ℝ} (hp : 1 < p) (hθ : θ = (4 * p)⁻¹) :
    ∀ᶠ h : ℝ in atTop, (1 + h) ^ 3 ≤ corMainMajorant θ h := by
  filter_upwards [cor_main_eventually_scales (C := 2) (D := 1) hp hθ le_rfl le_rfl,
    eventually_ge_atTop (1 : ℝ), cor_main_eventually_log_le_mul_sqrt one_pos] with h hs hh hl
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hlog : Real.log (1 + h) ≤ Real.log 2 + Real.log h := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hh₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hroot : 1 ≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt hh
  unfold corMainMajorant
  apply (Real.log_le_iff_le_exp (show 0 < (1 + h) ^ 3 by positivity)).mp
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have hb := hs.2.2.2.2.2.2.1
  linarith only [hlog, hroot, hb, hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end FPPLattice
