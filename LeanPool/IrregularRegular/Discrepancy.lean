/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.DegreeLaw
public import LeanPool.IrregularRegular.ProductVariance
public import LeanPool.IrregularRegular.BoundedDifference
import Mathlib.Tactic

/-! The mean absolute discrepancy of an integer weight on the degree classes. -/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace IrregularRegular

private theorem integral_abs_center_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hLp : MemLp X 2 μ) :
    (∫ ω, |X ω - ∫ z, X z ∂μ| ∂μ) ≤ Real.sqrt (variance X μ) := by
  let Y ω := |X ω - ∫ z, X z ∂μ|
  have hY : MemLp Y 2 μ := (hLp.sub (memLp_const _)).abs
  have hnon : 0 ≤ ∫ ω, Y ω ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hv := variance_nonneg Y μ
  rw [variance_eq_sub hY] at hv
  have hsq : (∫ ω, Y ω ^ 2 ∂μ) = variance X μ := by
    rw [variance_eq_integral hLp.aemeasurable]
    simp only [Y, sq_abs]
  have hh : (∫ ω, Y ω ∂μ) ^ 2 ≤ variance X μ := by
    change 0 ≤ (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, Y ω ∂μ) ^ 2 at hv
    linarith only [hv, hsq]
  exact (Real.le_sqrt hnon (variance_nonneg _ _)).2 hh

/-- The expectation of a Lipschitz weighted degree discrepancy is bounded by
`d√n` plus the bias of its target. This is the bound used for each weight
in Lemma 5.1. -/
theorem weighted_degree_mean_abs_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (f : ℕ → ℤ) (hf : ∀ a b, |f a - f b| ≤ |(a : ℤ) - (b : ℤ)|)
    (target : ℝ) :
    let X := fun x : V → ℝ => ∑ v, (f ((thresholdGraph G x).degree v) : ℝ)
    (∫ x, |target - X x| ∂labelMeasure V) ≤
      (d : ℝ) * Real.sqrt (Fintype.card V : ℝ) + |target - ∫ x, X x ∂labelMeasure V| := by
  classical
  let X := fun x : V → ℝ => ∑ v, (f ((thresholdGraph G x).degree v) : ℝ)
  let μ := labelMeasure V
  have hXm : Measurable X := Finset.measurable_fun_sum _ fun v _ =>
    (measurable_of_countable (fun k : ℕ => (f k : ℝ))).comp (measurable_threshold_degree G v)
  let M := (Fintype.card V : ℝ) * ((d : ℝ) + |(f 0 : ℝ)|)
  have hM (x : V → ℝ) : |X x| ≤ M := by
    have hpt (v : V) : |(f ((thresholdGraph G x).degree v) : ℝ)| ≤ (d : ℝ) + |(f 0 : ℝ)| := by
      let k := (thresholdGraph G x).degree v
      have hh : |(f k : ℝ) - (f 0 : ℝ)| ≤ k := by
        have hz : |f k - f 0| ≤ (k : ℤ) := by simpa using hf k 0
        exact_mod_cast hz
      have hkd : (k : ℝ) ≤ d := by
        exact_mod_cast degree_le_of_spanning hG (thresholdGraph_le G x) v
      calc
        _ = |((f k : ℝ) - (f 0 : ℝ)) + (f 0 : ℝ)| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hh.trans hkd) le_rfl)
    calc
      _ ≤ ∑ v, |(f ((thresholdGraph G x).degree v) : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : V, ((d : ℝ) + |(f 0 : ℝ)|) := sum_le_sum fun v _ => hpt v
      _ = M := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hLp : MemLp X 2 μ := memLp_of_bounded (Filter.Eventually.of_forall fun x => abs_le.mp (hM x))
    hXm.aestronglyMeasurable 2
  have hv : variance X μ ≤ (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := by
    have ht := variance_product_le uniformUnit X hXm M (2 * (d : ℝ)) hM
      (fun i x y h => by
        have hh := weighted_degree_bounded_difference G hG x y i h f hf
        dsimp [X]
        exact_mod_cast hh)
    simpa only [μ, labelMeasure, show (2 * (d : ℝ)) / 2 = d by ring] using ht
  have hE := integral_abs_center_le μ X hLp
  let m := ∫ x, X x ∂μ
  have hI : Integrable (fun x => |X x - m|) μ := (hLp.integrable (by norm_num) |>.sub
    (integrable_const _)).abs
  have hB (x : V → ℝ) : |target - X x| ≤ |X x - m| + |target - m| := by
    calc
      _ = |(target - m) + (m - X x)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_sub_comm m (X x), add_comm] using (abs_add_le (target - m) (m - X x))
  have hsum := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg (target - X
    x))
    (hI.add (integrable_const |target - m|)) (Filter.Eventually.of_forall hB)
  change (∫ x, |target - X x| ∂μ) ≤ (d : ℝ) * Real.sqrt (Fintype.card V : ℝ) + |target - m|
  simp only [Pi.add_apply] at hsum
  have hconst : (∫ _ : V → ℝ, |target - m| ∂μ) = |target - m| := by simp [μ]
  rw [integral_add hI (integrable_const _), hconst] at hsum
  refine hsum.trans (add_le_add (hE.trans ?_) le_rfl)
  have hn := Real.sqrt_le_sqrt hv
  rwa [Real.sqrt_mul' _ (sq_nonneg (d : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _), mul_comm] at hn

/-- A weight bounded by `d` in every degree class has target bias at most
`d(d+1)` when the target is admissible. -/
theorem weighted_target_bias {d n : ℕ} {q : Fin (d + 1) → ℕ}
    (hq : Admissible d n q) (f : ℕ → ℝ) (hf : ∀ k ≤ d, |f k| ≤ d) :
    |(∑ i : Fin (d + 1), f i.val * (q i : ℝ)) -
      ∑ i : Fin (d + 1), f i.val * ((n : ℝ) / ((d : ℝ) + 1))| ≤
      (d : ℝ) * ((d : ℝ) + 1) := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ i : Fin (d + 1), |f i.val * ((q i : ℝ) - (n : ℝ) / ((d : ℝ) + 1))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (d + 1), (d : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      have hqi : |(q i : ℝ) - (n : ℝ) / ((d : ℝ) + 1)| ≤ 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hq.2.2 i
      simpa only [mul_one] using mul_le_mul (hf i.val (Nat.le_of_lt_succ i.isLt)) hqi
        (abs_nonneg _) (Nat.cast_nonneg d)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_comm]

/-- Specialized per-weight bound for the admissible target in Lemma 5.1. -/
theorem weighted_discrepancy_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (q : Fin (d + 1) → ℕ) (hq : Admissible d (Fintype.card V) q)
    (f : ℕ → ℤ) (hf : ∀ a b, |f a - f b| ≤ |(a : ℤ) - (b : ℤ)|)
    (hb : ∀ k ≤ d, |f k| ≤ (d : ℤ)) :
    (∫ x, |(∑ i : Fin (d + 1), (f i.val : ℝ) * (q i : ℝ)) -
      ∑ v, (f ((thresholdGraph G x).degree v) : ℝ)| ∂labelMeasure V) ≤
      (d : ℝ) * Real.sqrt (Fintype.card V : ℝ) + (d : ℝ) * ((d : ℝ) + 1) := by
  classical
  have h := weighted_degree_mean_abs_le G hG f hf (∑ i : Fin (d + 1), (f i.val : ℝ) * (q i : ℝ))
  dsimp only at h
  rw [expected_weighted_degree G hG (fun k => (f k : ℝ))] at h
  exact h.trans (add_le_add le_rfl (weighted_target_bias hq (fun k => (f k : ℝ)) (fun k hk => by
    exact_mod_cast hb k hk)))

end IrregularRegular
