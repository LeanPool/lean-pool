/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Movement and initial arrival bounds for the pinned lag window. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem pow_gain_eventually_movement_le {a c₀ : ℝ} (hc₀ : 0 < c₀)
    (movementParameter : Option ℕ) (hconstant : ∀ m, movementParameter = some m → 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ powMovement a movementParameter n ∧
      400 * (powMovement a movementParameter n : ℝ) ≤ (n : ℝ) ^ c₀ := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (tendsto_rpow_atTop hc₀).comp ht
  cases movementParameter with
  | some m =>
    filter_upwards [hp.eventually_ge_atTop (400 * (m : ℝ))] with n hn
    exact ⟨hconstant m rfl, hn⟩
  | none =>
    have hlog := (isLittleO_log_rpow_atTop hc₀).comp_tendsto ht
    filter_upwards [hlog.bound (show (0 : ℝ) < 1 / 800 by norm_num),
      hp.eventually_ge_atTop (800 : ℝ),
      (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hl hlarge hlogone
    let x := Real.log n * Real.exp (-((Real.log (Real.log n)) ^ (a / 200)))
    have hlogpos : 0 < Real.log n := zero_lt_one.trans_le hlogone
    have hx : 0 < x := mul_pos hlogpos (Real.exp_pos _)
    have hle : x ≤ Real.log n :=
      mul_le_of_le_one_right hlogpos.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
          (Real.log_nonneg hlogone) _)))
    change 1 ≤ ⌈x⌉₊ ∧ 400 * (⌈x⌉₊ : ℝ) ≤ (n : ℝ) ^ c₀
    refine ⟨Nat.one_le_iff_ne_zero.mpr (fun h => ?_), ?_⟩
    · have hh := Nat.le_ceil x
      rw [h, Nat.cast_zero] at hh
      exact hx.not_ge hh
    · have hc := Nat.ceil_lt_add_one hx.le
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlogpos.le,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hl
      change 800 ≤ (n : ℝ) ^ c₀ at hlarge
      linarith only [hc, hle, hl, hlarge]

theorem pow_gain_eventually_vertical_lower
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {κ c₀ : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c₀)
    (i j : ℕ → ℤ)
    (hsep : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c₀ / 100 ≤ (j n : ℝ) - i n) :
    ∀ᶠ n : ℕ in atTop, P {ω |
      (stripTime 0 n ω (vtx 0 (i n)) (vtx 0 (j n))).toReal <
        (μ.val (pt2 0 1) - 2 * κ) * ((j n : ℝ) - i n)} ≤ 1 / 32 := by
  obtain ⟨B, K, δ, hB, hK, hδ, ht⟩ := pow_measure_exists_lower_failure F
    ⟨hexp, hzero⟩ P hP μ hμ κ hκ
  let R := Real.log (32 * K) / δ + |Real.log (32 * K) / δ|
  have hR : 0 ≤ R := by dsimp [R]; exact neg_le_iff_add_nonneg.mp (neg_abs_le _)
  have hbound : ENNReal.ofReal (K * Real.exp (-(δ * R))) ≤ 1 / 32 := by
    have h : Real.log (32 * K) ≤ δ * R := by
      have he := le_add_of_nonneg_right (a := Real.log (32 * K) / δ) (abs_nonneg (Real.log (32 * K)
        / δ))
      dsimp [R]
      linarith only [(div_le_iff₀ hδ).mp he]
    have he := Real.exp_le_exp.mpr (neg_le_neg h)
    rw [Real.exp_neg (Real.log (32 * K)), Real.exp_log (by positivity)] at he
    calc
      ENNReal.ofReal (K * Real.exp (-(δ * R))) ≤ ENNReal.ofReal (1 / 32) := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left he hK.le).trans_eq ?_
        field_simp
      _ = 1 / 32 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hp := (tendsto_rpow_atTop hc₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp.eventually_ge_atTop (100 * (B * (1 + R) / κ)),
    hsep, eventually_ge_atTop 2] with n hn hs hn₂
  let d : ℤ := j n - i n
  have hdEq : (d : ℝ) = (j n : ℝ) - i n := Int.cast_sub ..
  have hd : 0 ≤ (d : ℝ) := by rw [hdEq]; exact (by positivity : 0 ≤ (n : ℝ) ^ c₀ / 100).trans hs
  have hB' : B * (1 + R) ≤ κ * (d : ℝ) := by
    rw [mul_comm κ, ← div_le_iff₀ hκ, hdEq]
    change 100 * (B * (1 + R) / κ) ≤ (n : ℝ) ^ c₀ at hn
    linarith only [hn, hs]
  refine (measure_mono ?_).trans ((ht (i n) R hR).trans hbound)
  intro ω hω
  refine ⟨(0, d), ?_⟩
  have hfin : stripTime 0 n ω (vtx 0 (i n)) (vtx 0 (j n)) < ⊤ :=
    stripTime_lt_top (by exact_mod_cast hn₂) ω
      ⟨le_rfl, Int.natCast_nonneg n⟩ ⟨le_rfl, Int.natCast_nonneg n⟩
  have hfree := ENNReal.toReal_mono hfin.ne
    (passageTime_le_stripTime 0 n ω (vtx 0 (i n)) (vtx 0 (j n)))
  rw [ENNReal.coe_toReal] at hfree
  change (passageTime ω (vtx 0 (i n)) (vtx 0 (i n + d)) : ℝ) < _
  rw [show i n + d = j n by dsimp [d]; omega]
  have hnorm := pow_timeConstant_pt2_lower μ 0 (d : ℝ)
  simp only [Int.cast_zero, abs_zero, zero_add, abs_of_nonneg hd]
  rw [abs_of_nonneg hd, abs_zero, mul_zero, sub_zero] at hnorm
  change _ < _ at hω
  rw [← hdEq] at hω
  nlinarith only [hfree, hω, hnorm, hB']

end FPPLattice
