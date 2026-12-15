/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-! Marginal laws and linear operations for finite Gaussian walks. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

instance isProbabilityMeasure_gaussIncrLaw (ι : Type*) [Fintype ι] (v : ℝ≥0) :
    IsProbabilityMeasure (gaussIncrLaw ι v) := by
  unfold gaussIncrLaw
  infer_instance

@[fun_prop]
theorem measurable_gridWalk {K : ℕ} (i : ℤ) :
    Measurable (fun ξ : GridEdge K → ℝ => gridWalk ξ i) := by
  unfold gridWalk
  fun_prop

theorem hasLaw_sum_mul_gaussIncrLaw (ι : Type*) [Fintype ι] (v : ℝ≥0) (w : ι → ℝ) :
    HasLaw (fun ξ : ι → ℝ => ∑ j, w j * ξ j)
      (gaussianReal 0 (Real.toNNReal (∑ j, w j ^ 2) * v)) (gaussIncrLaw ι v) := by
  classical
  have h_eval : ∀ j : ι, HasLaw (fun ξ : ι → ℝ => ξ j) (gaussianReal 0 v)
      (gaussIncrLaw ι v) := fun j =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 v) j).hasLaw
  have h_mul (j : ι) : HasLaw (fun ξ : ι → ℝ => w j * ξ j)
      (gaussianReal 0 (Real.toNNReal (w j ^ 2) * v)) (gaussIncrLaw ι v) := by
    have hm : Measurable (fun x : ℝ => w j * x) := by fun_prop
    refine ⟨(hm.comp (measurable_pi_apply j)).aemeasurable, ?_⟩
    rw [show (fun ξ : ι → ℝ => w j * ξ j) = (w j * ·) ∘ (fun ξ => ξ j) by rfl,
      ← Measure.map_map hm (measurable_pi_apply j), (h_eval j).map_eq,
      gaussianReal_map_const_mul, mul_zero, Real.toNNReal_of_nonneg (sq_nonneg _)]
  have h_indep : iIndepFun (fun j (ξ : ι → ℝ) => w j * ξ j) (gaussIncrLaw ι v) :=
    iIndepFun_pi (fun j => (measurable_const.mul measurable_id :
      Measurable (fun x : ℝ => w j * x)).aemeasurable)
  suffices h : ∀ s : Finset ι, HasLaw (fun ξ : ι → ℝ => ∑ j ∈ s, w j * ξ j)
      (gaussianReal 0 (Real.toNNReal (∑ j ∈ s, w j ^ 2) * v)) (gaussIncrLaw ι v) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.toNNReal_zero, zero_mul, gaussianReal_zero_var]
    exact ⟨by fun_prop, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hms (l : ι) : Measurable (fun ξ : ι → ℝ => w l * ξ l) := by fun_prop
    have h_ind := (h_indep.indepFun_finsetSum_of_notMem hms hj).symm
    have heq : (∑ l ∈ s, fun ξ : ι → ℝ => w l * ξ l) =
        (fun ξ : ι → ℝ => ∑ l ∈ s, w l * ξ l) := by
      ext ξ
      exact Finset.sum_apply _ _ _
    rw [heq] at h_ind
    refine ⟨(hms j).aemeasurable.add ih.aemeasurable, ?_⟩
    have h := gaussianReal_add_gaussianReal_of_indepFun h_ind (h_mul j) ih
    rw [Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), add_mul]
    have hadd : ((fun ξ : ι → ℝ => w j * ξ j) + fun ξ => ∑ l ∈ s, w l * ξ l) =
        (fun ξ => w j * ξ j + ∑ l ∈ s, w l * ξ l) := by
      funext ξ
      exact Pi.add_apply _ _ _
    simpa only [hadd, zero_add] using h

private theorem gridWalk_filter_card {K : ℕ} {a b : ℤ}
    (ha : -(K : ℤ) ≤ a) (hb : b ≤ K) :
    (Finset.univ.filter fun j : GridEdge K => a ≤ (j : ℤ) ∧ (j : ℤ) < b).card =
      (b - a).toNat := by
  let e : GridEdge K ↪ ℤ := Function.Embedding.subtype _
  rw [← Finset.card_map e, ← Int.card_Ico]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨⟨j, Finset.mem_Ico.mpr ⟨ha.trans hj.1, hj.2.trans_le hb⟩⟩, hj, rfl⟩

private theorem gridCoeff_of_nonneg {i : ℤ} (hi : 0 ≤ i) (j : ℤ) :
    gridCoeff i j = if 0 ≤ j ∧ j < i then 1 else 0 := by
  unfold gridCoeff
  split_ifs with h h'
  · rfl
  · omega
  · rfl

private theorem gridCoeff_of_nonpos {i : ℤ} (hi : i ≤ 0) (j : ℤ) :
    gridCoeff i j = if i ≤ j ∧ j < 0 then -1 else 0 := by
  rw [gridCoeff, ite_eq_right (by omega)]

private theorem sum_gridCoeff {K : ℕ} {i : ℤ} (hi : |i| ≤ (K : ℤ)) :
    (∑ j : GridEdge K, gridCoeff i j) = i := by
  rcases abs_le.mp hi with ⟨hl, hu⟩
  rcases le_total 0 i with h | h
  · simp_rw [gridCoeff_of_nonneg h, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, gridWalk_filter_card (by omega) hu]
    rw [sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h
  · simp_rw [gridCoeff_of_nonpos h, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, gridWalk_filter_card hl (by omega)]
    have hn : 0 ≤ 0 - i := by omega
    have hc : (((0 - i).toNat : ℤ) : ℝ) = ((0 - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hn]
    push_cast at hc
    rw [hc]
    ring

private theorem sum_gridCoeff_sq {K : ℕ} {i : ℤ} (hi : |i| ≤ (K : ℤ)) :
    (∑ j : GridEdge K, gridCoeff i j ^ 2) = i.natAbs := by
  rcases abs_le.mp hi with ⟨hl, hu⟩
  rcases le_total 0 i with h | h
  · simp_rw [gridCoeff_of_nonneg h, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, gridWalk_filter_card (by omega) hu, sub_zero]
    congr 1
    omega
  · simp_rw [gridCoeff_of_nonpos h, ite_pow, neg_one_sq, zero_pow (by decide : 2 ≠ 0),
      ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, gridWalk_filter_card hl (by omega)]
    congr 1
    omega

theorem gridWalk_add_const {K : ℕ} (ξ : GridEdge K → ℝ) (c : ℝ) (i : ℤ)
    (hi : |i| ≤ (K : ℤ)) :
    gridWalk (ξ + fun _ => c) i = gridWalk ξ i + c * i := by
  simp only [gridWalk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_gridCoeff hi, mul_comm _ c]

theorem gridWalk_smul {K : ℕ} (ξ : GridEdge K → ℝ) (c : ℝ) (i : ℤ) :
    gridWalk (c • ξ) i = c * gridWalk ξ i := by
  simp only [gridWalk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem hasLaw_gridWalk (K : ℕ) (v : ℝ≥0) (i : ℤ) (hi : |i| ≤ (K : ℤ)) :
    HasLaw (fun ξ : GridEdge K → ℝ => gridWalk ξ i)
      (gaussianReal 0 ((i.natAbs : ℝ≥0) * v)) (gaussIncrLaw (GridEdge K) v) := by
  simpa only [gridWalk, sum_gridCoeff_sq hi, Real.toNNReal_natCast] using
    hasLaw_sum_mul_gaussIncrLaw (GridEdge K) v (fun j => gridCoeff i j)

theorem gaussIncrLaw_map_smul (ι : Type*) [Fintype ι] (v : ℝ≥0) (c : ℝ) :
    (gaussIncrLaw ι v).map (fun ξ => c • ξ) = gaussIncrLaw ι (Real.toNNReal (c ^ 2) * v) := by
  have h : (gaussianReal 0 v).map (c * ·) = gaussianReal 0 (Real.toNNReal (c ^ 2) * v) := by
    rw [gaussianReal_map_const_mul, mul_zero, Real.toNNReal_of_nonneg (sq_nonneg _)]
  have (_ : ι) : SigmaFinite ((gaussianReal 0 v).map (c * ·)) := by rw [h]; infer_instance
  unfold gaussIncrLaw
  change (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (fun ξ j => c * ξ j) = _
  rw [Measure.pi_map_pi (fun _ => by fun_prop)]
  simp only [h]

end FPPCurvature
