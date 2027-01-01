/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Block

/-! # Weights of field elements -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real

variable {K I J L : Type*} [NormedRing K] {u v : ℝ}

open scoped Classical in
/-- Nonzero-entry weight. -/
def weight (a : K) : ℝ := if a = 0 then 0 else max 1 ‖a‖

open scoped Classical in
@[simp] lemma weight_zero : weight (0:K) = 0 := by simp [weight]

open scoped Classical in
lemma weight_nn (a : K) : 0 ≤ weight a := by
  unfold weight
  split
  · exact le_rfl
  · exact zero_le_one.trans (le_max_left ..)

open scoped Classical in
lemma norm_weight (a : K) : ‖a‖ ≤ weight a := by
  by_cases h : a = 0 <;> simp [weight, h]

open scoped Classical in
lemma weight_ne {a : K} (h : a ≠ 0) : 1 ≤ weight a := by simp [weight, h]

open scoped Classical in
lemma weight_add (a b : K) : weight (a+b) ≤ weight a + weight b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases h : a+b = 0
  · rw [h, weight_zero]
    exact add_nonneg (weight_nn _) (weight_nn _)
  rw [weight, ite_eq_right h]
  exact max_le (le_add_of_le_of_nonneg (weight_ne ha) (weight_nn _))
    ((norm_add_le ..).trans (add_le_add (norm_weight _) (norm_weight _)))

open scoped Classical in
lemma weight_sum (s : Finset I) (f : I → K) :
    weight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weight (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weight_add ..).trans (add_le_add le_rfl ih)

open scoped Classical in
lemma weight_mul (a b : K) : weight (a*b) ≤ weight a * weight b := by
  by_cases h : a*b = 0
  · rw [h, weight_zero]
    exact mul_nonneg (weight_nn _) (weight_nn _)
  rw [weight, ite_eq_right h]
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  exact max_le (one_le_mul_of_one_le_of_one_le (weight_ne ha) (weight_ne hb))
    ((norm_mul_le ..).trans
        (mul_le_mul (norm_weight _) (norm_weight _) (norm_nonneg _) (weight_nn _)))

open scoped Classical in
/-- Log bound for nonzero entry count and norm. -/
def Guard (u : ℝ) (A : Matrix I J K) : Prop :=
  ∀ i, ∑' j, weight (A i j) ≤ exp u

namespace Guard
variable {A B : Matrix I J K}

open scoped Classical in
lemma iff [Fintype J] :
    Guard u A ↔ ∀ i, ∑ j, weight (A i j) ≤ exp u := by simp [Guard, tsum_fintype]

open scoped Classical in
lemma mono (h : Guard u A) (e : u ≤ v) : Guard v A :=
  fun i => (h i).trans (exp_le_exp.mpr e)

open scoped Classical in
lemma zero : Guard u (0 : Matrix I J K) := by simp [Guard, (exp_pos u).le]

open scoped Classical in
lemma neg (h : Guard u A) : Guard u (-A) := by simpa [Guard, weight] using h

open scoped Classical in
lemma add [Finite J] (h : Guard u A) (g : Guard v B) : Guard (max u v + 1) (A+B) := by
  cases nonempty_fintype J
  refine iff.mpr fun i => (Finset.sum_le_sum fun j _ => weight_add (A i j) (B i j)).trans ?_
  rw [Finset.sum_add_distrib]
  apply (add_le_add (iff.mp (h.mono (le_max_left u v)) i)
    (iff.mp (g.mono (le_max_right u v)) i)).trans
  rw [exp_add, ←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

open scoped Classical in
lemma sub [Finite J] (h : Guard u A) (g : Guard v B) : Guard (max u v + 1) (A-B) := by
  simpa [sub_eq_add_neg] using h.add g.neg

open scoped Classical in
lemma mul [Fintype J] [Finite L] {C : Matrix J L K}
    (h : Guard u A) (g : Guard v C) : Guard (u+v) (A*C) := by
  cases nonempty_fintype L
  apply iff.mpr; intro i
  simp only [Matrix.mul_apply]
  refine (Finset.sum_le_sum fun l _ => weight_sum _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => weight_mul _ _).trans ?_
  simp only [← Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (iff.mp g j) (weight_nn _)).trans
      ?_
  rw [← Finset.sum_mul, exp_add]
  exact mul_le_mul_of_nonneg_right (iff.mp h i) (exp_pos _).le

open scoped Classical in
lemma row [Fintype J] (h : Guard u A) (i) : ∑ j, ‖A i j‖ ≤ exp u :=
  (Finset.sum_le_sum fun _ _ => norm_weight _).trans (iff.mp h i)

open scoped Classical in
lemma entry [Finite J] (h : Guard u A) (i j) : ‖A i j‖ ≤ exp u := by
  cases nonempty_fintype J
  exact (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (row h i)

open scoped Classical in
lemma dense [Finite J] (h : ∀ i j, ‖A i j‖ ≤ exp u) (hu : 0 ≤ u)
    (hj : (Nat.card J : ℝ) ≤ exp v) : Guard (u+v) A := by
  cases nonempty_fintype J
  have b i j : weight (A i j) ≤ exp u := by
    unfold weight
    split
    · exact (exp_pos _).le
    · exact max_le (one_le_exp_iff.mpr hu) (h i j)
  rw [Nat.card_eq_fintype_card] at hj
  refine iff.mpr fun i => (Finset.sum_le_sum fun j _ => b i j).trans ?_
  simpa [exp_add, mul_comm] using mul_le_mul_of_nonneg_right hj (exp_pos u).le

open scoped Classical in
lemma mask [Finite J] (h : Guard u A) (p : ∀ i j, B i j = 0 ∨ B i j = A i j) : Guard u B := by
  cases nonempty_fintype J
  apply iff.mpr; intro i
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (iff.mp h i)
  rcases p i j with e | e
  · rw [e, weight_zero]; exact weight_nn _
  rw [e]

open scoped Classical in
lemma diagonal [DecidableEq I] [Finite I] (a : I → K) (hu : 0 ≤ u)
    (ha : ∀ i, ‖a i‖ ≤ exp u) : Guard u (Matrix.diagonal a) := by
  cases nonempty_fintype I
  apply iff.mpr; intro i
  rw [Finset.sum_eq_single i _ (by simp)]
  · rw [Matrix.diagonal_apply_eq, weight]
    split
    · exact (exp_pos _).le
    exact max_le (one_le_exp_iff.mpr hu) (ha _)
  · intro j _ h
    rw [Matrix.diagonal_apply_ne _ h.symm, weight_zero]

open scoped Classical in
lemma one [NormOneClass K] [DecidableEq I] [Finite I] : Guard 0 (1 : Matrix I I K) :=
  diagonal _ le_rfl (by simp)

open scoped Classical in
lemma pow [NormOneClass K] [Fintype I] [DecidableEq I] {A : Matrix I I K}
    (h : Guard u A) (n : ℕ) : Guard (n*u) (A^n) := by
  induction n with
  | zero => simpa using (one (I := I) (K := K))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul ih h

open scoped Classical in
lemma support [Fintype J] [DecidableEq K] (h : Guard u A) (i) :
    ((Finset.univ.filter fun j => A i j ≠ 0).card : ℝ) ≤ exp u := by
  rw [Finset.card_filter]
  push_cast
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (iff.mp h i)
  split
  · exact weight_ne ‹_›
  exact weight_nn _

open scoped Classical in
lemma viaRows [Finite J] [Finite L] {C : Matrix I L K}
    (f : I → J ↪ L)
    (off : ∀ i l, l ∉ Set.range (f i) → C i l = 0)
    (each : ∀ i, ∑' j, weight (C i (f i j)) ≤ exp u) : Guard u C := by
  cases nonempty_fintype J
  cases nonempty_fintype L
  refine iff.mpr fun i => ?_
  have hj := each i
  rw [tsum_fintype] at hj
  refine le_of_eq_of_le (Fintype.sum_of_injective (f i) (f i).injective _ (fun l => weight (C i l))
      ?_ (fun _ => rfl)).symm hj
  intro l hl
  rw [off i l hl, weight_zero]

end Guard
end OAI.NumberTheory.RankCircuits.Glaze
