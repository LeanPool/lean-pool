/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Heights
import Mathlib.Tactic.Linarith

/-! Scale comparisons and the deterministic lower bound on the sum of the piece scores. -/

public section

open scoped BigOperators

namespace FPPCurvature

theorem variation_scale_arithmetic {s m : ℕ} (hm : 1 ≤ m) (hl : 2 ≤ s / m) :
    (1 : ℝ) ≤ (s / m : ℕ) ∧ ((s / m : ℕ) : ℝ) ≤ s ∧
      (s : ℝ) / (s / m : ℕ) ≤ 2 * m ∧ 2 * (s : ℝ) / m ≤ 3 * (s / m : ℕ) := by
  let l := s / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hls : (l : ℝ) ≤ s := by exact_mod_cast (Nat.div_le_self s m)
  have hs : (s : ℝ) < ((l : ℝ) + 1) * (m : ℝ) := by
    exact_mod_cast (show s < (l + 1) * m from Nat.lt_mul_of_div_lt (by omega) (by omega))
  refine ⟨by linarith, hls, (div_le_iff₀ (by linarith : 0 < (l : ℝ))).2 ?_,
    (div_le_iff₀ hm').2 ?_⟩
  · have hh := mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ 2 * l by linarith) hm'.le
    nlinarith only [hs, hh]
  · have hh := mul_le_mul_of_nonneg_right (show 2 * ((l : ℝ) + 1) ≤ 3 * l by linarith) hm'.le
    nlinarith only [hs, hh]

theorem variation_scale_budgets {m r Q q : ℝ} (hm : 1 ≤ m) (hr : 0 ≤ r) (hrm : r ≤ 2 * m)
    (hq : 0 < q) (hQ : 0 ≤ Q) (h : Q ≤ Real.sqrt r * q) :
    m ^ ((1 : ℝ) / 4) * Q ≤ 2 * m * q ∧
      m ^ ((1 : ℝ) / 4) * Q ^ 2 ≤ (2 * m ^ 2) * q ^ 2 := by
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  have hs : Real.sqrt r ≤ 2 * Real.sqrt m := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hm₀]
    nlinarith only [hrm, hm]
  have hquarter : m ^ ((1 : ℝ) / 4) ≤ Real.sqrt m := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hquarter' : m ^ ((1 : ℝ) / 4) ≤ m := by
    calc
      _ ≤ m ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
      _ = m := Real.rpow_one m
  have hpow : Q ^ 2 ≤ r * q ^ 2 := by
    have hh := pow_le_pow_left₀ hQ h 2
    rwa [mul_pow, Real.sq_sqrt hr] at hh
  constructor
  · calc
      _ ≤ Real.sqrt m * (2 * Real.sqrt m * q) := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_right hs hq.le)
      _ = _ := by
        linear_combination 2 * q * (Real.sq_sqrt hm₀)
  · calc
      _ ≤ m * (2 * m * q ^ 2) := by
        gcongr
        exact hpow.trans (mul_le_mul_of_nonneg_right hrm (sq_nonneg _))
      _ = _ := by ring

theorem variation_initial_height {m : ℕ} (hm : 1 ≤ m) {u w : ℝ} (hw : 0 < w)
    (hu : |u| ≤ (2 * (m : ℝ) ^ 2) * w) :
    ⌊u / w⌋ ∈ Set.Icc (-(3 * (m : ℤ) ^ 2)) (3 * (m : ℤ) ^ 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have habs : |u / w| ≤ 2 * (m : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos hw]
    exact (div_le_iff₀ hw).2 hu
  have hh := variation_floor_abs_sub_le (u / w) 0
  simp only [Int.floor_zero, sub_zero] at hh
  have hh' := hh.trans (add_le_add_left habs 1)
  have hf : |(⌊u / w⌋ : ℝ)| ≤ 3 * (m : ℝ) ^ 2 := by
    nlinarith only [hh', hm', sq_nonneg ((m : ℝ) - 1)]
  exact ⟨by exact_mod_cast (abs_le.mp hf).1, by exact_mod_cast (abs_le.mp hf).2⟩

theorem variation_score_budget {m : ℕ} (u A : ℕ → ℝ) (tail : ℝ)
    {q w c B : ℝ} (hq : 0 < q) (hw : 0 < w) (hc : 0 < c)
    (hcost : (∑ j ∈ Finset.range m, A j) + tail ≤ 2 * m * q)
    (hbad : B * m < ∑ j ∈ Finset.range m,
      (|((⌊u (j + 1) / w⌋ - ⌊u j / w⌋ : ℤ) : ℝ)| + max 0 (-A j) / q)) :
    min 1 c / 3 * (B * m + ∑ j ∈ Finset.range m,
      |((⌊u (j + 1) / w⌋ - ⌊u j / w⌋ : ℤ) : ℝ)|) - (2 * (c + 2) / 3) * m ≤
      (∑ j ∈ Finset.range m, max 0 (-A j / q + c * |u (j + 1) - u j| / w)) +
        max 0 (-tail / q) := by
  let v (j : ℕ) := |((⌊u (j + 1) / w⌋ - ⌊u j / w⌋ : ℤ) : ℝ)|
  let N := ∑ j ∈ Finset.range m, max 0 (-A j) / q
  let V := ∑ j ∈ Finset.range m, v j
  let S := (∑ j ∈ Finset.range m, max 0 (-A j / q + c * |u (j + 1) - u j| / w)) +
    max 0 (-tail / q)
  have hNS : N ≤ S := by
    apply le_add_of_le_of_nonneg _ (le_max_left ..)
    apply Finset.sum_le_sum
    intro j _
    rw [← max_div_div_right hq.le, zero_div]
    refine max_le_max le_rfl (le_add_of_nonneg_right ?_)
    positivity
  have hVS : c * V - (c + 2) * m ≤ S := by
    have hpiece (j : ℕ) :
        -A j / q + c * (v j - 1) ≤ max 0 (-A j / q + c * |u (j + 1) - u j| / w) := by
      have hh := variation_floor_abs_sub_le (u (j + 1) / w) (u j / w)
      rw [← sub_div, abs_div, abs_of_pos hw] at hh
      refine le_trans ?_ (le_max_right ..)
      have hh' := mul_le_mul_of_nonneg_left (show v j - 1 ≤ |u (j + 1) - u j| / w by
        dsimp only [v]; linarith only [hh]) hc.le
      linarith only [hh', mul_div_assoc c |u (j + 1) - u j| w]
    have hs := Finset.sum_le_sum (s := Finset.range m) (fun j _ => hpiece j)
    have hsdiv : (∑ j ∈ Finset.range m, -A j / q) =
        -(∑ j ∈ Finset.range m, A j) / q := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
    simp only [Finset.sum_add_distrib, hsdiv, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    have hneg : -(2 * (m : ℝ)) ≤ (-((∑ j ∈ Finset.range m, A j) + tail)) / q := by
      apply (le_div_iff₀ hq).2
      linarith only [hcost, neg_mul (2 * (m : ℝ)) q]
    rw [neg_add, add_div] at hneg
    have ht := le_max_right (0 : ℝ) (-tail / q)
    dsimp only [S, V]
    linarith only [hs, hneg, ht]
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => div_nonneg (le_max_left ..) hq.le
  let d := min 1 c
  have hd : 0 ≤ d := (lt_min one_pos hc).le
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) c) hN
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) c) hV
  rw [Finset.sum_add_distrib] at hbad
  have h₃ := mul_le_mul_of_nonneg_left (show B * m ≤ V + N from hbad.le) hd
  change d / 3 * (B * m + V) - (2 * (c + 2) / 3) * m ≤ S
  nlinarith only [hNS, hVS, h₁, h₂, h₃]

end FPPCurvature
