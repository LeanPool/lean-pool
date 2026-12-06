/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Refill.Redraw
public import LeanPool.C185WholeSquare.C185Changed.Boundary
public import LeanPool.C185WholeSquare.C185General.Experiment

/-! The refill applies to the actual §18 marked Poisson law obtained
from full ternary block cells. Its error uses only measured signed
coefficient differences, not the possibly large common intensity. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set Filter C185General C185Fine C185Changed
open scoped NNReal Topology
namespace C185Refill

/-- A rare observation cell for the ordinary segment of length `q - 1`. -/
abbrev Mark (P : Pair) (q : ℕ) := Rare (ordinary P (m:=q-1))

/-- The mark has a nonzero letter among the outer eight positions on either side. -/
def atBoundary (P : Pair) (q : ℕ) (i : Mark P q) : Prop :=
  ∃ j ∈ outerEight (q-1), i.val j≠0

/-- Use reference means for boundary marks and the selected material means elsewhere. -/
def hybrid (P : Pair) (q : ℕ) (B : ℝ≥0) (v : Bool) : Mark P q→ℝ≥0 :=
  replaceRate (atBoundary P q) (means P q B v) (means P q B true)

open scoped Classical in
theorem actual_period_boundary_redraw (P : Pair) (q : ℕ) (B : ℝ≥0) (v : Bool) :
    MeasurePreserving (inserted (atBoundary P q))
      ((poissonLaw (means P q B v)).prod
        (poissonLaw (fun i : {i : Mark P q // atBoundary P q i} => means P q B true i.val)))
      (poissonLaw (hybrid P q B v)) :=
  exact_reference_redraw (atBoundary P q) _ _

theorem true_rate_nonnegative (P : Pair) (M : submatch P) (q : ℕ) (v : Bool) (i : Mark P q) :
    0 ≤ coeffAt P v i.val 4 := by
  have z := Classical.not_not.mp i.property
  have w : ∀ j<4, coeffAt P v i.val j=0 := fun j hj =>
    (low_transfer P M v i.val j hj).symm.trans (z.1 j hj)
  exact coeff_nonnegative i.val (P v).tail 4 le_rfl w

theorem actual_rate_value (P : Pair) (M : submatch P) (q : ℕ) (B : ℝ≥0) (v : Bool) (i : Mark P q) :
    (means P q B v i:ℝ) = ((B:ℝ)^2/(q:ℝ))*coeffAt P v i.val 4 := by
  unfold means rate
  simp [Real.coe_toNNReal _ (true_rate_nonnegative P M q v i)]

open scoped Classical in
theorem only_boundary_changes (P : Pair) (M : submatch P) (q : ℕ) (B : ℝ≥0) (i : Mark P q) :
    |(means P q B false i:ℝ) -(hybrid P q B false i:ℝ)| =
      if atBoundary P q i then ((B:ℝ)^2/(q:ℝ))*|cellChange P i.val| else 0 := by
  have n : (0:ℝ) ≤ (B:ℝ)^2/(q:ℝ) := by positivity
  by_cases h : atBoundary P q i
  · rw [hybrid,replaceRate,ite_eq_left h,ite_eq_left h,actual_rate_value P M,actual_rate_value P M,
      ←mul_sub,abs_mul,abs_of_nonneg n]
    congr 1
    unfold cellChange
    exact abs_sub_comm _ _
  · simp [hybrid,replaceRate,h]

open scoped Classical in
theorem boundary_actual_mark_sum (P : Pair) (q : ℕ) :
    (∑ i ∈ (univ.filter (atBoundary P q) : Finset (Mark P q)), |cellChange P i.val|)
      ≤ ∑ y ∈ informativeAt P (outerEight (q-1)), |cellChange P y| := by
  let U := (univ.filter (atBoundary P q) : Finset (Mark P q))
  let embed : Mark P q ↪ Cell (q-1) := ⟨Subtype.val,Subtype.val_injective⟩
  have ss : U.map embed ⊆ informativeAt P (outerEight (q-1)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have C : cellChange P i.val≠0 := sub_ne_zero.mpr (Classical.not_not.mp i.property).2
    exact mem_filter.mpr ⟨mem_univ _,C,(mem_filter.mp hi).2⟩
  calc
    _ = ∑ y ∈ U.map embed, |cellChange P y| := (sum_map U embed (fun y=>|cellChange P y|)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ss (fun _ _ _=>abs_nonneg _)

/-- Coefficient bound used to control the change in boundary-mark intensities. -/
def boundaryConstant (P : Pair) : ℝ :=
  (16:ℝ)*(3:ℝ)^15*((3:ℝ)^15*boundRun P)

theorem period_rate_difference (P : Pair) (M : submatch P) (q : ℕ) (B : ℝ≥0) (v : Bool) :
    (∑ i : Mark P q, |(means P q B v i:ℝ)-(hybrid P q B v i:ℝ)|)
      ≤ ((B:ℝ)^2/(q:ℝ))*boundaryConstant P := by
  classical
  cases v
  · simp_rw [only_boundary_changes P M]
    rw [←sum_filter,←mul_sum]
    exact mul_le_mul_of_nonneg_left ((boundary_actual_mark_sum P q).trans (boundary_rate_mass P M))
      (by positivity)
  · simp only [hybrid, replaceRate, ite_self, sub_self, abs_zero, sum_const_zero]
    unfold boundaryConstant boundRun
    positivity

/-- Discarding the outer-eight informative marks and refilling them from
one reference law costs only the actual signed intensity difference.
Interior counts are retained verbatim by the separately checked map. -/
theorem period_refill_tv (P : Pair) (M : submatch P) (q : ℕ) (B : ℝ≥0) (v : Bool) :
    let cost := ((B:ℝ)^2/(q:ℝ))*boundaryConstant P
    C185Poisson.tv (C185Poisson.pois (means P q B v)) (C185Poisson.pois (hybrid P q B v))
      ≤ 1-Real.exp (-cost) ∧
    C185Poisson.tv (C185Poisson.pois (means P q B v)) (C185Poisson.pois (hybrid P q B v))
      ≤ cost := by
  intro cost
  have t := poisson_tv_common_excess (means P q B v) (hybrid P q B v)
  have bd := period_rate_difference P M q B v
  have e := Real.exp_le_exp.mpr (neg_le_neg bd)
  have h := t.trans (sub_le_sub_left e 1)
  exact ⟨h,h.trans (by linarith only [Real.add_one_le_exp (-cost)])⟩

theorem reference_reconstruction_exact (P : Pair) (q : ℕ) (B : ℝ≥0) :
    hybrid P q B true=means P q B true := by
  funext i
  simp [hybrid,replaceRate]

theorem boundary_refill_limit (P : Pair) (M : submatch P) (B : ℝ≥0) (v : Bool) :
    Tendsto (fun q : ℕ => C185Poisson.tv (C185Poisson.pois (means P q B v))
      (C185Poisson.pois (hybrid P q B v))) atTop (𝓝 0) := by
  have lim := (tendsto_const_div_atTop_nhds_zero_nat ((B:ℝ)^2)).mul_const (boundaryConstant P)
  rw [zero_mul] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro q
    exact div_nonneg (tsum_nonneg fun _=>abs_nonneg _) (by norm_num)
  · intro q
    exact (period_refill_tv P M q B v).2

end C185Refill
