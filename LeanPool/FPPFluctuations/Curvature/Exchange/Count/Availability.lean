/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Invol.FirstSuccess
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card

/-! Availability counts and the telescoping sum for the first-success index
(pl:5101–5105, pl:5124). -/

@[expose] public section

open MeasureTheory Set

namespace FPPCurvature

variable {Ω : Type*}

/-- `a_j = #{i < j : x ∈ L i}` (pl:5103). -/
noncomputable def availCount (L : ℕ → Set Ω) (j : ℕ) (x : Ω) : ℕ := by
  classical
  exact ((Finset.range j).filter fun i => x ∈ L i).card

/-- `T = a_{j_*}`, the number of available changes strictly before the first success (pl:5103). -/
noncomputable def availBeforeSuccess (J : ℕ) (G L : ℕ → Set Ω) (x : Ω) : ℕ :=
  availCount L (firstSuccess J G x) x

private theorem availCount_zero (L : ℕ → Set Ω) (x : Ω) : availCount L 0 x = 0 := by
  simp only [availCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty]


private theorem availCount_succ (L : ℕ → Set Ω) (j : ℕ) (x : Ω) : open scoped Classical in
    availCount L (j + 1) x = availCount L j x + (if x ∈ L j then 1 else 0) := by
  classical
  have hj : j ∉ (Finset.range j).filter (fun i => x ∈ L i) :=
    fun h => Finset.notMem_range_self (Finset.mem_filter.mp h).1
  by_cases hx : x ∈ L j
  · simp only [availCount, Finset.range_add_one, Finset.filter_insert, hx, ite_true,
      Finset.card_insert_of_notMem hj]
  · simp only [availCount, Finset.range_add_one, Finset.filter_insert, hx, ite_false, add_zero]

private theorem availCount_pow_succ_sub (L : ℕ → Set Ω) (w : ℝ) (j : ℕ) (x : Ω) :
    (w - 1) * (L j).indicator (fun y => w ^ availCount L j y) x =
      w ^ availCount L (j + 1) x - w ^ availCount L j x := by
  classical
  rw [availCount_succ]
  by_cases hx : x ∈ L j
  · rw [indicator_of_mem hx, ite_eq_left hx, pow_succ, sub_mul, one_mul, mul_comm w]
  · rw [indicator_of_notMem hx, ite_eq_right hx, add_zero, sub_self, mul_zero]

/-- The telescoping identity behind x:exp (pl:5124): `(w − 1) ∑_{j < j_*} 1_{L_j} w^{a_j} = w^T −
1`.
-/
theorem sub_one_mul_sum_availCount (J : ℕ) (G L : ℕ → Set Ω) (w : ℝ) (x : Ω) :
    (w - 1) * ∑ j ∈ Finset.range J,
        ({y | j < firstSuccess J G y} ∩ L j).indicator (fun y => w ^ availCount L j y) x =
      w ^ availBeforeSuccess J G L x - 1 := by
  let n := firstSuccess J G x
  let term (j : ℕ) :=
    ({y | j < firstSuccess J G y} ∩ L j).indicator (fun y => w ^ availCount L j y) x
  have hsubset : Finset.range n ⊆ Finset.range J :=
    Finset.range_mono (firstSuccess_le J G x)
  have htrim : ∑ j ∈ Finset.range n, term j = ∑ j ∈ Finset.range J, term j := by
    refine Finset.sum_subset hsubset (fun j _ hj => ?_)
    have hmissing : x ∉ {y | j < firstSuccess J G y} ∩ L j := by
      intro hx
      exact hj (Finset.mem_range.mpr hx.1)
    exact indicator_of_notMem hmissing _
  change (w - 1) * ∑ j ∈ Finset.range J, term j = w ^ availCount L n x - 1
  rw [← htrim, Finset.mul_sum]
  calc
    ∑ j ∈ Finset.range n, (w - 1) * term j =
        ∑ j ∈ Finset.range n, (w ^ availCount L (j + 1) x - w ^ availCount L j x) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < firstSuccess J G x := Finset.mem_range.mp hj
      have hterm : term j = (L j).indicator (fun y => w ^ availCount L j y) x := by
        dsimp only [term]
        by_cases hx : x ∈ L j
        · have hi : x ∈ {y | j < firstSuccess J G y} ∩ L j := ⟨hj', hx⟩
          rw [indicator_of_mem hi, indicator_of_mem hx]
        · have hmissing : x ∉ {y | j < firstSuccess J G y} ∩ L j := fun hm => hx hm.2
          rw [indicator_of_notMem hmissing, indicator_of_notMem hx]
      rw [hterm, availCount_pow_succ_sub]
    _ = w ^ availCount L n x - w ^ availCount L 0 x :=
      Finset.sum_range_sub (fun j => w ^ availCount L j x) n
    _ = w ^ availCount L n x - 1 := by rw [availCount_zero, pow_zero]

variable [MeasurableSpace Ω]

theorem measurable_availCount {L : ℕ → Set Ω} (hL : ∀ i, MeasurableSet (L i)) (j : ℕ) :
    Measurable (availCount L j) := by
  classical
  induction j with
  | zero =>
    rw [show availCount L 0 = fun _ : Ω => 0 from funext (availCount_zero L)]
    exact measurable_const
  | succ j ih =>
    have hsucc : Measurable (fun x => availCount L j x + 1) :=
      (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp ih
    have hsplit : availCount L (j + 1) =
        fun x => if x ∈ L j then availCount L j x + 1 else availCount L j x := by
      funext x
      rw [availCount_succ]
      by_cases hx : x ∈ L j
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx, add_zero]
    rw [hsplit]
    exact Measurable.ite (hL j) hsucc ih

end FPPCurvature
