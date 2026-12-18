/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.EntireL
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Star.Real

/-!
# Uniform growth of `entireL χ` on `re s ≥ 1/2`

Everything down to `norm_regularL_le_linear` contains modified code from grh
`src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` lines 30–275 (lsernau/grh-lean
@ 72fead1, Copyright 2026 Anthropic, PBC, Apache-2.0, same pin); the line numbers below are in that
file. Changes: namespace `New` → `ErdosGRH`, coercions made explicit, names qualified.
grh's `ATTRIBUTION.md` records that `norm_regularL_le_linear` adapts Mathlib's
`LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₃`.
The only new statement is `norm_entireL_le`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Filter Topology Asymptotics
open scoped ArithmeticFunction.vonMangoldt

open GRH (entireL)

namespace ErdosGRH

section Transform

variable {r : ℝ → ℂ} {C : ℝ} {s : ℂ}

/-- Source `:36`. -/
theorem norm_mul_cpow_neg_add_one_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) {t : ℝ}
    (ht : 1 < t) : ‖r t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht), neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (h_bound t ht) (by positivity)

/-- Source `:43`. -/
theorem integrableOn_mul_cpow_of_bounded (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ r t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  exact ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)

/-- Source `:50`. -/
theorem norm_integral_mul_cpow_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    ‖∫ t : ℝ in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(s + 1))‖ ≤ C / s.re := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)
    _ = C / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt h_exp one_pos, Real.one_rpow, neg_add,
        neg_add_cancel_right, neg_div_neg_eq, mul_one_div]

/-- Source `:63`. -/
theorem differentiableAt_integral_mul_cpow (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))) s := by
  classical
  let f : ℝ → ℂ := (Ioi 1).indicator r
  have h_mellin (z : ℂ) : ∫ t in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1)) = mellin f (-z) := by
    rw [mellin, ← inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      ← setIntegral_indicator measurableSet_Ioi]
    simp [f, indicator, mul_comm, sub_eq_add_neg, add_comm]
  have f_bound (t : ℝ) : ‖f t‖ ≤ |C| := by
    by_cases ht : 1 < t <;> simp [f, ht, (h_bound t _).trans (le_abs_self C)]
  have f_loc : LocallyIntegrable f :=
    (locallyIntegrable_const |C|).mono (hr.indicator measurableSet_Ioi).aestronglyMeasurable
      (.of_forall fun t ↦ by simpa using f_bound t)
  have f_top : f =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    .of_bound |C| (.of_forall fun t ↦ by simpa using f_bound t)
  have f_bot : f =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t (ht : t < 1)
    simp [f, ht.le]
  simp only [h_mellin]
  exact (mellin_differentiableAt_of_isBigO_rpow (f_loc.locallyIntegrableOn _) f_top
    (by simpa : (-s).re < 0) f_bot (by simp)).comp s differentiableAt_id.neg

end Transform

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Source `:93`. The mean value of `χ` over the classes mod `N`. -/
def charMean : ℂ := (∑ a : ZMod N, χ a) / N

/-- Source `:96`. -/
theorem norm_charMean_le_one : ‖charMean χ‖ ≤ 1 := by
  have h_sum : ‖∑ a : ZMod N, χ a‖ ≤ N := by
    simpa using norm_sum_le_of_le Finset.univ fun a _ ↦ χ.norm_le_one a
  rw [charMean, norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ h_sum N.cast_nonneg

/-- Source `:103`. -/
theorem charMean_eq_zero (hχ : χ ≠ 1) : charMean χ = 0 := by
  rw [charMean, MulChar.sum_eq_zero_of_ne_one hχ, zero_div]

/-- Source `:108`. -/
theorem sum_range_char_add (M : ℕ) :
    ∑ n ∈ Finset.range N, χ (M + n : ℕ) = N * charMean χ := by
  rw [charMean, mul_div_cancel₀ _ (NeZero.natCast_ne N ℂ),
    ← Equiv.sum_comp (Equiv.addLeft (M : ZMod N))]
  have val_natCast : ∀ n ∈ Finset.range N, (n : ZMod N).val = n :=
    fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)
  exact Finset.sum_nbij' (fun n ↦ (n : ZMod N)) ZMod.val (by simp) (by simp [ZMod.val_lt])
    val_natCast (fun a _ ↦ ZMod.natCast_zmod_val a) (by simp)

/-- Source `:120`. Pólya-type partial-sum bound, uniform in `N`. -/
theorem norm_sum_char_sub_le {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x‖ ≤ 2 * N := by
  let S (M : ℕ) : ℂ := ∑ n ∈ Finset.range M, (χ (1 + n : ℕ) - charMean χ)
  have S_periodic : Function.Periodic S N := by
    intro M
    simp only [S, Finset.sum_range_add, add_eq_left, ← add_assoc]
    rw [Finset.sum_sub_distrib, sum_range_char_add, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_self]
  have S_le (M : ℕ) : ‖S M‖ ≤ 2 * M := by
    have term_le (n : ℕ) : ‖χ (1 + n : ℕ) - charMean χ‖ ≤ 2 :=
      (norm_sub_le_of_le (χ.norm_le_one _) (norm_charMean_le_one χ)).trans_eq one_add_one_eq_two
    exact (norm_sum_le_of_le (Finset.range M) fun n _ ↦ term_le n).trans_eq (by simp [mul_comm])
  have h_mod : ((⌊x⌋₊ % N : ℕ) : ℝ) + 1 ≤ N := mod_cast Nat.mod_lt _ (NeZero.pos N)
  have h_split : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x =
      S ⌊x⌋₊ - charMean χ * (x - ⌊x⌋₊ : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [S, Finset.sum_sub_distrib]
    ring
  calc
    _ ≤ ‖S (⌊x⌋₊ % N)‖ + ‖charMean χ‖ * |x - ⌊x⌋₊| := by
      rw [h_split, S_periodic.map_mod_nat, ← Real.norm_eq_abs, ← norm_real, ← norm_mul]
      exact norm_sub_le _ _
    _ ≤ 2 * (⌊x⌋₊ % N : ℕ) + 1 * 1 := by
      gcongr
      exacts [S_le _, norm_charMean_le_one χ, Nat.abs_sub_floor_le hx]
    _ ≤ 2 * N := by linarith

/-- Source `:181`. -/
theorem differentiableAt_regularL {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularL χ) s := by
  have h_denom_diff : DifferentiableAt ℂ (fun z : ℂ ↦ if χ = 1 then z else 1) s := by
    split_ifs <;> fun_prop
  have h_denom_ne : (if χ = 1 then s else 1) ≠ 0 := by
    split_ifs
    exacts [ne_zero_of_re_pos hs, one_ne_zero]
  exact (GRH.analyticAt_entireL χ s).differentiableAt.div h_denom_diff h_denom_ne

/-- Source `:191`. -/
theorem regularL_eq {s : ℂ} (hs : 1 < s.re) :
    regularL χ s = LSeries (fun n : ℕ ↦ χ n) s / s * (s - if χ = 1 then 1 else 0) := by
  have hs_zero : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [regularL, entireL, ← χ.LFunction_eq_LSeries hs]
  split_ifs with hχ
  · rw [hχ, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (ne_of_apply_ne re hs.ne')]
    field
  · field

/-- Source `:202`. -/
theorem norm_sub_ite_le {p : Prop} [Decidable p] {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖s - if p then 1 else 0‖ ≤ ‖s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  split_ifs
  · simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im]
    linarith
  · simp

/-- Linear growth of the regular part for `1 / 2 ≤ s.re`, uniformly in the modulus `N`. -/
theorem norm_regularL_le_linear {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖regularL χ s‖ ≤ 1 + 4 * N * ‖s‖ := by
  let κ : ℂ := charMean χ
  let δ : ℂ := if χ = 1 then 1 else 0
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - κ * t
  let Φ (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 2 * N := norm_sum_char_sub_le χ (by linarith)
  have series_eq (z : ℂ) (hz : 1 < z.re) :
      LSeries (fun n : ℕ ↦ χ n) z = z * (Φ z + κ / (z - 1)) := by
    have h_exp : (-z).re < -1 := by simpa
    have h_sum : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ‖χ n‖) =O[atTop]
        fun M : ℕ ↦ (M : ℝ) ^ (1 : ℝ) := by
      refine isBigO_of_le _ fun M ↦ ?_
      have sum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ n‖ ≤ M := by
        simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1 fun n _ ↦ χ.norm_le_one n
      simpa [abs_of_nonneg, Finset.sum_nonneg] using sum_le
    have h_main : κ / (z - 1) = ∫ t in Ioi (1 : ℝ), κ * (t : ℂ) ^ (-z) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow,
        neg_add_eq_sub, ← neg_sub z, neg_div_neg_eq, mul_one_div]
    have h_int_r : IntegrableOn (fun t : ℝ ↦ r t * (t : ℂ) ^ (-(z + 1))) (Ioi 1) :=
      integrableOn_mul_cpow_of_bounded r_meas r_le (by linarith)
    have h_int_main : IntegrableOn (fun t : ℝ ↦ κ * (t : ℂ) ^ (-z)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt h_exp one_pos).const_mul κ
    rw [LSeries_eq_mul_integral' _ zero_le_one hz h_sum, h_main,
      ← integral_add h_int_r h_int_main]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans ht).ne'
    simp only [r, neg_add, cpow_add _ _ ht_ne, cpow_neg_one]
    field
  have far_right (z : ℂ) (hz : 1 < z.re) : regularL χ z = κ + Φ z * (z - δ) := by
    have hz_one : z - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hz)
    rw [regularL_eq χ hz, series_eq z hz,
      mul_div_cancel_left₀ _ (ne_zero_of_re_pos (by linarith))]
    by_cases hχ : χ = 1
    · simp only [δ, ite_eq_left hχ]
      field
    · simp [δ, κ, ite_eq_right hχ, charMean_eq_zero χ hχ]
  have identity : EqOn (regularL χ) (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} := by
    have analytic {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z) :
        AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦ (hF z hz).differentiableWithinAt)
        (isOpen_re_gt 0)
    have h_right : AnalyticOnNhd ℂ (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} :=
      analytic fun z hz ↦
        ((differentiableAt_integral_mul_cpow r_meas r_le hz).mul (by fun_prop)).const_add κ
    have h_near_two : regularL χ =ᶠ[𝓝 2] fun z ↦ κ + Φ z * (z - δ) :=
      eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far_right
    exact (analytic fun z ↦ differentiableAt_regularL χ).eqOn_of_preconnected_of_eventuallyEq
      h_right (convex_halfSpace_re_gt 0).isPreconnected (by simp) h_near_two
  have hs_pos : 0 < s.re := by linarith
  calc
    ‖regularL χ s‖ ≤ ‖κ‖ + ‖Φ s‖ * ‖s - δ‖ := by
      rw [identity hs_pos, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ 1 + 2 * N / s.re * ‖s‖ := by
      gcongr
      exacts [norm_charMean_le_one χ, norm_integral_mul_cpow_le r_le hs_pos, norm_sub_ite_le hs]
    _ ≤ 1 + 2 * N / (1 / 2) * ‖s‖ := by gcongr
    _ = 1 + 4 * N * ‖s‖ := by ring

/-- `‖entireL χ s‖ ≤ 4N (1 + ‖s‖)²` on `re s ≥ 1/2`: for `χ ≠ 1`, `entireL = regularL`; for
`χ = 1`, `entireL χ s = s · regularL χ s`. This is the `growth` field of `BridgeInput` with
`M = 4N`. -/
theorem norm_entireL_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖entireL χ s‖ ≤ 4 * N * (1 + ‖s‖) ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hreg := norm_regularL_le_linear χ hs
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hnorm := norm_nonneg s
  have key : 1 + 4 * N * ‖s‖ ≤ 4 * N * (1 + ‖s‖) := by nlinarith
  by_cases hχ : χ = 1
  · have heq : entireL χ s = s * regularL χ s := by
      rw [regularL, ite_eq_left hχ]
      field
    rw [heq, norm_mul]
    calc ‖s‖ * ‖regularL χ s‖ ≤ (1 + ‖s‖) * (4 * N * (1 + ‖s‖)) := by
          gcongr
          · linarith
          · linarith
      _ = 4 * N * (1 + ‖s‖) ^ 2 := by ring
  · have heq : entireL χ s = regularL χ s := by
      rw [regularL, ite_eq_right hχ, div_one]
    rw [heq]
    calc ‖regularL χ s‖ ≤ 4 * N * (1 + ‖s‖) := hreg.trans key
      _ ≤ 4 * N * (1 + ‖s‖) ^ 2 := by
          have : (1 + ‖s‖) ≤ (1 + ‖s‖) ^ 2 := by nlinarith
          have h4 : (0 : ℝ) ≤ 4 * N := by positivity
          exact mul_le_mul_of_nonneg_left this h4

end ErdosGRH
