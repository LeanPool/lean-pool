/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Summation of the exponentially weighted union over the initial height and its increments. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPCurvature

private theorem variation_summable_exp_abs {d : ℝ} (hd : 0 < d) :
    Summable (fun z : ℤ => Real.exp (-(d * |(z : ℝ)|))) := by
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-d)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have happ (n : ℕ) : Real.exp (-(d * (n : ℝ))) = Real.exp (-d) ^ n := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  apply Summable.of_nat_of_neg_add_one
  · convert hs using 1
    ext n
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using happ n
  · convert hs.comp_injective Nat.succ_injective using 1
    ext n
    simpa only [Function.comp_apply, Int.cast_negSucc, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, abs_neg, Nat.cast_succ,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)] using happ (n + 1)

private theorem variation_tsum_prod_fin (f : ℤ → ℝ≥0∞) (m : ℕ) :
    (∑' u : Fin m → ℤ, ∏ i, f (u i)) = (∑' z, f z) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) := (Fin.consEquiv fun _ => ℤ)
    rw [← e.tsum_eq, tsum_prod']
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, pow_succ, mul_comm]

private theorem variation_height_card (m : ℕ) (hm : 1 ≤ m) : (Fintype.card (Set.Icc (-(3 * (m :
  ℤ)^2)) (3 * (m : ℤ)^2)) : ℝ) ≤
      7 * (m : ℝ)^2 := by
    have hc := Int.card_fintype_Icc_of_le _ _
      (show -(3 * (m : ℤ)^2) ≤ 3 * (m : ℤ)^2 + 1 by nlinarith [sq_nonneg (m : ℤ)])
    have hc' : (Fintype.card (Set.Icc (-(3 * (m : ℤ)^2)) (3 * (m : ℤ)^2)) : ℝ) =
        3 * (m : ℝ)^2 + 1 - -(3 * (m : ℝ)^2) := by exact_mod_cast hc
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hc']
    nlinarith only [hm', sq_nonneg ((m : ℝ) - 1)]

private theorem variation_height_tsum (d : ℝ) (hd : 0 < d) (H : ℝ) (m : ℕ) :
    (∑' u : Fin m → ℤ, ENNReal.ofReal (Real.exp (H - d * ∑ i, |((u i : ℤ) : ℝ)|))) =
      ENNReal.ofReal (Real.exp H * (∑' z : ℤ, Real.exp (-(d * |(z : ℝ)|))) ^ m) := by
  let f (z : ℤ) := Real.exp (-(d * |(z : ℝ)|))
  let J := ∑' z, f z
  have hf (z : ℤ) : 0 ≤ f z := (Real.exp_pos _).le
  have hJ : 0 ≤ J := tsum_nonneg hf
  have hexp (u : Fin m → ℤ) :
      ENNReal.ofReal (Real.exp (H - d * ∑ i, |((u i : ℤ) : ℝ)|)) =
        ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f (u i)) := by
    rw [sub_eq_add_neg, ← neg_mul, Finset.mul_sum, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos
      _).le,
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    simp only [f, neg_mul]
  simp_rw [hexp]
  rw [ENNReal.tsum_mul_left, variation_tsum_prod_fin (fun z => ENNReal.ofReal (f z)),
    ← ENNReal.ofReal_tsum_of_nonneg hf (variation_summable_exp_abs hd),
    ← ENNReal.ofReal_pow hJ, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The initial height index and list of signed height increments in the variation count. -/
abbrev VariationHeightIndex (m : ℕ) :=
  Set.Icc (-(3 * (m : ℤ)^2)) (3 * (m : ℤ)^2) × (Fin m → ℤ)

private theorem variation_height_weight_sum (d : ℝ) (hd : 0 < d) (H : ℝ) (m : ℕ) :
    (∑' u : VariationHeightIndex m, ENNReal.ofReal
      (Real.exp (H - d * ∑ i, |((u.2 i : ℤ) : ℝ)|))) =
    ENNReal.ofReal ((Fintype.card (Set.Icc (-(3 * (m : ℤ)^2)) (3 * (m : ℤ)^2)) : ℝ) *
      (Real.exp H * (∑' z : ℤ, Real.exp (-(d * |(z : ℝ)|))) ^ m)) := by
  rw [tsum_prod']
  conv_lhs => arg 1; intro u; rw [variation_height_tsum d hd H m]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private theorem variation_height_exp_absorb (m : ℕ) (hm : 1 ≤ m) (H J : ℝ) (hJ : 0 ≤ J) :
    (Fintype.card (Set.Icc (-(3 * (m : ℤ)^2)) (3 * (m : ℤ)^2)) : ℝ) * (Real.exp H * J ^ m) ≤
      7 * Real.exp (H + (J + 2) * m) := by
  have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hpoly : (m : ℝ)^2 ≤ Real.exp (2 * m) := by
    rw [show 2 * (m : ℝ) = m + m by ring, Real.exp_add, pow_two]
    have h := Real.add_one_le_exp (m : ℝ)
    exact mul_le_mul (by linarith only [h]) (by linarith only [h]) hm' (Real.exp_pos _).le
  have hpow : J ^ m ≤ Real.exp (J * m) := by
    rw [mul_comm J, Real.exp_natCast_mul]
    have h : J ≤ Real.exp J := by linarith only [Real.add_one_le_exp J]
    exact pow_le_pow_left₀ hJ h _
  calc
    _ ≤ (7 * Real.exp (2 * m)) * (Real.exp H * Real.exp (J * m)) :=
      mul_le_mul
        ((variation_height_card m hm).trans (mul_le_mul_of_nonneg_left hpoly (by norm_num)))
        (mul_le_mul_of_nonneg_left hpow (Real.exp_pos H).le)
        (mul_nonneg (Real.exp_pos H).le (pow_nonneg hJ _)) (by positivity)
    _ = _ := by
      rw [show H + (J + 2) * m = 2 * m + (H + J * m) by ring, Real.exp_add, Real.exp_add]
      ring

theorem variation_measure_height_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℝ} (hd : 0 < d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (H : ℝ) (E : VariationHeightIndex m → Set Ω),
      (∀ u, P (E u) ≤ ENNReal.ofReal
        (Real.exp (H - d * ∑ i, |((u.2 i : ℤ) : ℝ)|))) →
      P (⋃ u, E u) ≤ ENNReal.ofReal (7 * Real.exp (H + L * m)) := by
  let J := ∑' z : ℤ, Real.exp (-(d * |(z : ℝ)|))
  have hJ : 0 ≤ J := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨J + 2, by positivity, ?_⟩
  intro m hm H E hE
  calc
    P (⋃ u, E u) ≤ ∑' u, P (E u) := measure_iUnion_le _
    _ ≤ _ := tsum_le_tsum hE
    _ = _ := variation_height_weight_sum d hd H m
    _ ≤ _ := ENNReal.ofReal_le_ofReal (variation_height_exp_absorb m hm H J hJ)

end FPPCurvature
