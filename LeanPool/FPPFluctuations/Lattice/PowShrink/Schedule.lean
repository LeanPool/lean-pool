/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Movement bounds and loss parameters for the two shrink schedules. -/

public section

namespace FPPLattice

open Filter

private theorem pow_shrink_schedule_variable (a l₀ τ : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ᶠ l : ℝ in atTop,
        let L := 10 * Real.log l
        let M := powShrinkFactor (a / 200) l
        2 ≤ L ∧ L ≤ l / 2 ∧ l₀ ≤ l - L ∧ 1 ≤ M ∧
          ∀ n : ℕ, l ≤ Real.log n → Real.log n ≤ 7 * l →
            0 < powMovement a none n ∧
            (powMovement a none n : ℝ) * (ε / M + Real.exp (-(4 / 5) * L)) < τ := by
  let ε := min (1 / 4) (τ / 32)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hετ : ε ≤ τ / 32 := min_le_right ..
  have hσ : 0 < a / 200 := by positivity
  have hσ₁ : a / 200 ≤ 1 := by linarith only [ha']
  refine ⟨ε, hε, min_le_left .., ?_⟩
  have hlogsmall := (Real.isLittleO_log_id_atTop.bound (show 0 < (1 / 20 : ℝ) by norm_num))
  have hdecay := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 by norm_num)).eventually
    (gt_mem_nhds (show 0 < τ / 16 by positivity))
  filter_upwards [hlogsmall, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (max 1 (2 * l₀)), hdecay] with l hsmall hlog hl hdecay
  let L := 10 * Real.log l
  let M := powShrinkFactor (a / 200) l
  have hl₁ : 1 ≤ l := (le_max_left ..).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hlog),
    id_eq, abs_of_pos hl₀] at hsmall
  have hL : 2 ≤ L := by dsimp [L]; linarith only [hlog]
  have hL' : L ≤ l / 2 := by dsimp [L]; linarith only [hsmall]
  have hM : 1 ≤ M := by
    have hr := Real.rpow_le_rpow_of_exponent_le hlog hσ₁
    rw [Real.rpow_one] at hr
    dsimp [M, powShrinkFactor]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul,
      ← Real.exp_log hl₀, Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith only [hr, hlog])
  refine ⟨hL, hL', by linarith only [hL', (le_max_right (1 : ℝ) (2 * l₀)).trans hl], hM,
    fun n hn hn' => ?_⟩
  have hnlog : 0 < Real.log n := hl₀.trans_le hn
  have hpow : (Real.log l) ^ (a / 200) ≤ (Real.log (Real.log n)) ^ (a / 200) :=
    Real.rpow_le_rpow (zero_le_one.trans hlog) (Real.log_le_log hl₀ hn) hσ.le
  let z := Real.log n * Real.exp (-((Real.log (Real.log n)) ^ (a / 200)))
  have hz : 0 < z := mul_pos hnlog (Real.exp_pos _)
  have hmove : powMovement a none n = ⌈z⌉₊ := rfl
  have hceil : (powMovement a none n : ℝ) < z + 1 := by rw [hmove]; exact Nat.ceil_lt_add_one hz.le
  have hmove₀ : 0 < powMovement a none n := by
    rw [hmove]
    exact Nat.ceil_pos.mpr hz
  have hzM : z ≤ 7 * M := by
    dsimp [z, M, powShrinkFactor]
    have he := Real.exp_le_exp.mpr (show -((Real.log (Real.log n)) ^ (a / 200)) ≤
        -((Real.log l) ^ (a / 200)) / 2 by
      have hh := Real.rpow_nonneg (zero_le_one.trans hlog) (a / 200)
      linarith only [hpow, hh])
    simpa only [mul_assoc] using mul_le_mul hn' he (Real.exp_pos _).le (by positivity : 0 ≤ 7 * l)
  have hmoveM : (powMovement a none n : ℝ) ≤ 8 * M := by linarith only [hceil, hzM, hM]
  have hM' : M ≤ l := by
    dsimp [M, powShrinkFactor]
    exact mul_le_of_le_one_right hl₀.le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg (zero_le_one.trans hlog)
        _)) (by norm_num)))
  have hD : M * Real.exp (-(4 / 5) * L) < τ / 16 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hM' (Real.exp_pos _).le)
    change l ^ (-(7 : ℝ)) < τ / 16 at hdecay
    convert hdecay using 1
    dsimp [L]
    rw [Real.rpow_def_of_pos hl₀]
    nth_rw 1 [← Real.exp_log hl₀]
    rw [← Real.exp_add]
    congr 1; ring
  refine ⟨hmove₀, ?_⟩
  have hh : (powMovement a none n : ℝ) * (ε / M + Real.exp (-(4 / 5) * L)) ≤
      8 * ε + 8 * (M * Real.exp (-(4 / 5) * L)) := by
    apply (mul_le_mul_of_nonneg_right hmoveM (by positivity)).trans_eq
    rw [mul_add, mul_assoc, mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hM))]
    ring
  linarith only [hh, hD, hετ, hτ]

/-- Both movement regimes make the total loss smaller than any prescribed threshold. -/
theorem pow_shrink_schedule (a : ℝ) (movementParameter : Option ℕ)
    (hm : (movementParameter = none ∧ 0 < a ∧ a < 1) ∨
      (∃ m : ℕ, movementParameter = some m ∧ 0 < m ∧ a = 200))
    (l₀ τ : ℝ) (hτ : 0 < τ) :
    ∃ ε L₀ : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 2 ≤ L₀ ∧
      ∀ᶠ l : ℝ in atTop,
        let L := if movementParameter.isNone then 10 * Real.log l else L₀
        let M := if movementParameter.isNone then powShrinkFactor (a / 200) l else 1
        2 ≤ L ∧ L ≤ l / 2 ∧ l₀ ≤ l - L ∧ 1 ≤ M ∧
          ∀ n : ℕ, l ≤ Real.log n → Real.log n ≤ 7 * l →
            0 < powMovement a movementParameter n ∧
            (powMovement a movementParameter n : ℝ) * (ε / M + Real.exp (-(4 / 5) * L)) < τ := by
  rcases hm with ⟨rfl, ha, ha'⟩ | ⟨m, rfl, hm, rfl⟩
  · obtain ⟨ε, hε, hε', h⟩ := pow_shrink_schedule_variable a l₀ τ ha ha' hτ
    exact ⟨ε, 2, hε, hε', le_rfl, h⟩
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  let ε := min (1 / 4) (τ / (2 * m))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨L, hL'⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℝ)).and
      (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 / 5 by norm_num))).const_mul (m :
          ℝ)).eventually
          (gt_mem_nhds (show (m : ℝ) * 0 < τ / 2 by simpa only [mul_zero] using
            (show 0 < τ / 2 by positivity)))))
  obtain ⟨hL₂, hLsmall⟩ := hL' L le_rfl
  refine ⟨ε, L, hε, min_le_left .., hL₂, ?_⟩
  filter_upwards [eventually_ge_atTop (max (2 * L) (l₀ + L))] with l hl
  refine ⟨hL₂, ?_, ?_, le_rfl, fun n _ _ => ⟨hm, ?_⟩⟩
  · change L ≤ l / 2
    linarith only [(le_max_left (2 * L) (l₀ + L)).trans hl]
  · change l₀ ≤ l - L
    linarith only [(le_max_right (2 * L) (l₀ + L)).trans hl]
  · change (m : ℝ) * (ε / 1 + Real.exp (-(4 / 5) * L)) < τ
    change (m : ℝ) * Real.exp (-(4 / 5 * L)) < τ / 2 at hLsmall
    have hε' := (le_div_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).mp
      (min_le_right (1 / 4 : ℝ) (τ / (2 * m)))
    rw [div_one, mul_add, neg_mul]
    linarith only [hε', hLsmall]

end FPPLattice
