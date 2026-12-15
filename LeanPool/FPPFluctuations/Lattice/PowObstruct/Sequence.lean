/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt

/-! Movement bounds and the sequence selection used to apply POW-GAIN. -/

public section

open Filter
open scoped Topology

namespace FPPLattice

theorem pow_obstruct_eventually_pin_slope {a d eta : ℝ} (hd : 0 < d) (hde : d ≤ eta)
    (movementParameter : Option ℕ) (hm : ∀ᶠ n : ℕ in atTop, 1 ≤ powMovement a movementParameter n) :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ (-4 : ℝ) ≤ d / (powMovement a movementParameter n : ℝ) ∧
      0 ≤ d / (powMovement a movementParameter n : ℝ) ∧
      d / (powMovement a movementParameter n : ℝ) ≤ eta := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmove : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧
      (powMovement a movementParameter n : ℝ) ≤ 2 * Real.log n := by
    cases movementParameter with
    | some m =>
      filter_upwards [hlog.eventually_ge_atTop (max 1 (m : ℝ))] with n hn
      have h₁ : 1 ≤ Real.log n := (le_max_left ..).trans hn
      have h₂ : (m : ℝ) ≤ Real.log n := (le_max_right ..).trans hn
      refine ⟨h₁, ?_⟩
      change (m : ℝ) ≤ _
      linarith only [h₁, h₂]
    | none =>
      filter_upwards [hlog.eventually_ge_atTop 1] with n hn
      let L := Real.log n
      have hL₁ : 1 ≤ L := hn
      have hL : 0 < L := zero_lt_one.trans_le hL₁
      let x := L * Real.exp (-((Real.log L) ^ (a / 200)))
      have hx : 0 ≤ x := mul_nonneg hL.le (Real.exp_nonneg _)
      have hh := Nat.ceil_lt_add_one hx
      have hle : x ≤ L :=
        mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (Real.rpow_nonneg (Real.log_nonneg hn) _)))
      refine ⟨hn, ?_⟩
      change (⌈x⌉₊ : ℝ) ≤ 2 * L
      linarith only [hh, hle, hL₁]
  have hs : Tendsto (fun n : ℕ => 2 * Real.log n ^ (-3 : ℝ)) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hlog).const_mul (2 : ℝ)
    simpa only [mul_zero, Function.comp_apply] using hh
  filter_upwards [hm, hmove, hs.eventually (eventually_le_nhds hd)] with n hm ⟨hl, hm'⟩ hs
  have hm₁ : (1 : ℝ) ≤ powMovement a movementParameter n := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm₁
  refine ⟨(le_div_iff₀ hm₀).mpr ?_, div_nonneg hd.le hm₀.le,
    (div_le_self hd.le hm₁).trans hde⟩
  have hl₀ := zero_lt_one.trans_le hl
  have hh := mul_le_mul_of_nonneg_left hm' (Real.rpow_nonneg hl₀.le (-4 : ℝ))
  have he : Real.log n ^ (-4 : ℝ) * (2 * Real.log n) = 2 * Real.log n ^ (-3 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add_one hl₀.ne']
    norm_num
  exact hh.trans (he ▸ hs)

theorem pow_obstruct_sqrt_ratio {w e : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hw : Tendsto w atTop atTop) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Tendsto (fun n => K * min (e n) (Real.sqrt (w n)) / w n) atTop (𝓝 0) := by
  have hs := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hw)
  have ht : Tendsto (fun n => K * (Real.sqrt (w n))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hs.const_mul K
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [he, hw.eventually_ge_atTop 1] with n he hn
    exact div_nonneg (mul_nonneg hK (le_min he (Real.sqrt_nonneg _))) (zero_le_one.trans hn)
  · filter_upwards [hw.eventually_ge_atTop 1] with n hn
    have hw₀ := zero_lt_one.trans_le hn
    have hs₀ := Real.sqrt_pos.mpr hw₀
    calc
      _ ≤ K * Real.sqrt (w n) / w n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right ..) hK) hw₀.le
      _ = _ := by
        apply (div_eq_iff hw₀.ne').mpr
        calc
          _ = K * (Real.sqrt (w n))⁻¹ * (Real.sqrt (w n)) ^ 2 := by field_simp
          _ = _ := by rw [Real.sq_sqrt hw₀.le]

/-- An eventual result for every admissible selection is eventually uniform over the candidates. -/
theorem pow_obstruct_eventually_all_of_selection {A : Type*} [Nonempty A]
    {valid good : ℕ → A → Prop} (hvalid : ∀ᶠ n in atTop, ∃ a, valid n a)
    (h : ∀ a : ℕ → A, (∀ᶠ n in atTop, valid n (a n)) → ∀ᶠ n in atTop, good n (a n)) :
    ∀ᶠ n in atTop, ∀ a, valid n a → good n a := by
  classical
  let pick (n : ℕ) : A := if hb : ∃ a, valid n a ∧ ¬ good n a then hb.choose
    else if hv : ∃ a, valid n a then hv.choose else Classical.choice inferInstance
  have hp : ∀ᶠ n in atTop, valid n (pick n) := by
    filter_upwards [hvalid] with n hn
    by_cases hb : ∃ a, valid n a ∧ ¬ good n a
    · simpa only [pick, dite_eq_left hb] using hb.choose_spec.1
    · simpa only [pick, dite_eq_right hb, dite_eq_left hn] using hn.choose_spec
  filter_upwards [h pick hp] with n hn a ha
  by_contra hb
  have he : ∃ a, valid n a ∧ ¬ good n a := ⟨a, ha, hb⟩
  exact he.choose_spec.2 (by simpa only [pick, dite_eq_left he] using hn)

end FPPLattice
