/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-!
# Entropy of pooled samples

Pooling disjoint empirical samples cannot decrease the sum of their
total entropy costs. Components with empty sample weight need no support
or logarithmic positivity premise.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open scoped BigOperators

/-- Direct Gibbs inequality including zeros outside the sample support. -/
private theorem cross_log_le_self {A : Type*} [Fintype A] (p v : A → ℝ)
    (pn : ∀ a, 0 ≤ p a) (vn : ∀ a, 0 ≤ v a)
    (ps : ∑ a, p a = 1) (vs : ∑ a, v a = 1)
    (support : ∀ a, 0 < p a → 0 < v a) :
    (∑ a, p a * Real.log (v a)) ≤ ∑ a, p a * Real.log (p a) := by
  have point (a : A) : p a * Real.log (v a) ≤ p a * Real.log (p a)+(v a-p a) := by
    by_cases H : p a=0
    · simpa [H] using vn a
    · have pa := lt_of_le_of_ne (pn a) (Ne.symm H)
      have va := support a pa
      have C := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos va pa)) (pn a)
      rw [Real.log_div va.ne' pa.ne',mul_sub] at C
      have E : p a * (v a / p a) = v a := by
        field_simp [H]
      rw [mul_sub,E,mul_one] at C
      exact sub_le_iff_le_add.mp C |>.trans_eq (add_comm _ _)
  calc
    _ ≤ ∑ a, (p a * Real.log (p a)+(v a-p a)) :=
      Finset.sum_le_sum (fun a _ => point a)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ps,vs,sub_self,add_zero]


/-- Weighted entropy costs of the components are bounded above by the cost
of their pooled law. A zero weight needs no local normalization. -/
theorem weighted_log_pool_le {I A : Type*} [Fintype I] [Fintype A]
    (weight : I → ℝ) (p : I → A → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hn : ∀ i a, 0 ≤ p i a)
    (hwone : (∑ i, weight i) = 1)
    (hpone : ∀ i, 0 < weight i → (∑ a, p i a) = 1) :
    let q := fun a : A => ∑ i, weight i * p i a
    (∑ a, q a * Real.log (q a)) ≤
      ∑ i, weight i * ∑ a, p i a * Real.log (p i a) := by
  let q := fun a : A => ∑ i, weight i * p i a
  have hq (a : A) : 0 ≤ q a :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hn i a)
  have hsum (i : I) : weight i * (∑ a, p i a) = weight i := by
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    · rw [hpone i h, mul_one]
  have hqone : (∑ a, q a) = 1 := by
    simp only [q, Finset.sum_comm (s := (Finset.univ : Finset A)), ← Finset.mul_sum,
      hsum, hwone]
  have hsupport (i : I) (hi : 0 < weight i) (a : A) (ha : 0 < p i a) :
      0 < q a := by
    exact (mul_pos hi ha).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hn j a)) (Finset.mem_univ i))
  change (∑ a, q a * Real.log (q a)) ≤ _
  calc
    _ = ∑ i, weight i * ∑ a, p i a * Real.log (q a) := by
      simp only [q, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hw i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left
          (cross_log_le_self (p i) q (hn i) hq (hpone i h) hqone (hsupport i h)) h.le

/-- Law of a sampled finite set of observations, with totalized empty case. -/
noncomputable def finiteSampleLaw {I A : Type*} [DecidableEq A]
    (S : Finset I) (x : I → A) (a : A) : ℝ :=
  ((S.filter fun i => x i = a).card : ℝ) / (S.card : ℝ)

/-- The empirical frequency of each sample value is nonnegative. -/
theorem finiteSampleLaw_nonnegative {I A : Type*} [DecidableEq A]
    (S : Finset I) (x : I → A) (a : A) : 0 ≤ finiteSampleLaw S x a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem sample_partition_card {I A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset I) (x : I → A) :
    (∑ a : A, (S.filter fun i => x i = a).card) = S.card :=
  (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm

/-- The empirical frequencies of a nonempty finite sample sum to one. -/
theorem finiteSampleLaw_normalized {I A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset I) (x : I → A) (hS : S.Nonempty) : ∑ a, finiteSampleLaw S x a = 1 := by
  simp only [finiteSampleLaw, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Nat.cast_sum, sample_partition_card, mul_inv_cancel₀ (Nat.cast_pos.mpr hS.card_pos).ne']

/-- Partitioning a sample and then mixing its local laws by their sample
fractions reproduces the full sampled law. -/
theorem finiteSampleLaw_pool {I J A : Type*} [Fintype J] [DecidableEq J] [DecidableEq A]
    (S : Finset I) (bucket : I → J) (x : I → A) (a : A) :
    (∑ j : J, finiteSampleLaw S bucket j *
      finiteSampleLaw (S.filter fun i => bucket i = j) x a) =
      finiteSampleLaw S x a := by
  have eq (j : J) : (S.filter fun i => bucket i = j).filter (fun i => x i = a) =
      (S.filter fun i => x i = a).filter (fun i => bucket i = j) := by
    simp only [Finset.filter_filter, and_comm]
  have e (j : J) : finiteSampleLaw S bucket j *
      finiteSampleLaw (S.filter fun i => bucket i = j) x a =
      (((S.filter fun i => x i = a).filter (fun i => bucket i = j)).card : ℝ) / (S.card : ℝ) := by
    unfold finiteSampleLaw
    by_cases hz : (S.filter fun i => bucket i = j).card = 0
    · have he := Finset.card_eq_zero.mp hz
      rw [← eq, he]
      simp
    · have hzr : ((S.filter fun i => bucket i = j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
      rw [← eq]
      simp only [div_eq_mul_inv]
      field_simp [hzr]
  simp_rw [e, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sample_partition_card]
  rfl

/-- Local entropy costs, weighted by their sample fractions, do not exceed
the entropy cost of the global empirical law on the same observations. -/
theorem finiteSampleLaw_log_pool {I J A : Type*}
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    (S : Finset I) (bucket : I → J) (x : I → A) (hS : S.Nonempty) :
    (∑ a, finiteSampleLaw S x a * Real.log (finiteSampleLaw S x a)) ≤
      ∑ j, finiteSampleLaw S bucket j *
        ∑ a, finiteSampleLaw (S.filter fun i => bucket i = j) x a *
          Real.log (finiteSampleLaw (S.filter fun i => bucket i = j) x a) := by
  have h := weighted_log_pool_le (finiteSampleLaw S bucket)
    (fun j => finiteSampleLaw (S.filter fun i => bucket i = j) x)
    (finiteSampleLaw_nonnegative S bucket) (fun j => finiteSampleLaw_nonnegative _ x)
    (finiteSampleLaw_normalized S bucket hS) (by
      intro j hj
      apply finiteSampleLaw_normalized
      apply Finset.card_pos.mp
      unfold finiteSampleLaw at hj
      by_cases hz : (S.filter fun i => bucket i = j).card = 0
      · simp [hz] at hj
      · exact Nat.pos_of_ne_zero hz)
  simpa only [finiteSampleLaw_pool S bucket x] using h

/-- Exact transport of the empirical mass of a finite sample along a
bijection of its sample index set. -/
theorem finiteSampleLaw_reindex {I J A : Type*} [Fintype I] [DecidableEq A]
    (S : Finset J) (e : I ≃ {j // j ∈ S}) (obs : J → A) (a : A) :
    finiteSampleLaw Finset.univ (fun i => obs (e i).val) a =
      finiteSampleLaw S obs a := by
  classical
  unfold finiteSampleLaw
  have hd : Fintype.card I = S.card :=
    (Fintype.card_congr e).trans (Fintype.card_coe S)
  rw [Finset.card_univ, hd]
  congr 2
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    _ = ∑ j : {j // j ∈ S}, if obs j.val = a then (1 : ℕ) else 0 := by
      exact e.sum_comp (fun j : {j // j ∈ S} => if obs j.val = a then (1 : ℕ) else 0)
    _ = _ := Finset.sum_coe_sort S (fun j => if obs j = a then (1 : ℕ) else 0)

end Agafonov.Algthermo
