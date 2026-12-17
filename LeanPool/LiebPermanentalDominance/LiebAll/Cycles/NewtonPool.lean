/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.RatioProd

/-! # Weak majorization for falling factorial coefficients -/

public section

namespace LiebAll.Cycles.Width

open Finset

variable {s : Finset ℕ} {x y : ℕ → ℚ} {i n : ℕ}

/-- The kth unit-step forward difference of the product of shifted site values. -/
@[expose] def diffProd (s : Finset ℕ) (x : ℕ → ℚ) (k : ℕ) (t : ℚ) :=
  ((fwdDiff 1)^[k] (fun a => ∏ j ∈ s, (x j+a))) t

theorem diffProd_succ (s : Finset ℕ) (x : ℕ → ℚ) (k : ℕ) (t : ℚ) :
    diffProd s x (k+1) t = diffProd s x k (t+1) - diffProd s x k t := by
  rw [diffProd, Function.iterate_succ_apply']
  rfl

theorem diffProd_insert (hi : i ∉ s) (x : ℕ → ℚ) (k : ℕ) (t : ℚ) :
    diffProd (insert i s) x (k+1) t = (x i+t+(k+1)) * diffProd s x (k+1) t +
      (k+1) * diffProd s x k t := by
  induction k generalizing t with
  | zero =>
    rw [diffProd_succ, diffProd_succ]
    simp only [diffProd, Function.iterate_zero_apply, prod_insert hi, Nat.cast_zero]
    ring
  | succ k ih =>
    rw [diffProd_succ, ih, ih, diffProd_succ s x (k+1), diffProd_succ s x k t]
    push_cast
    ring

private theorem diffProd_empty (x : ℕ → ℚ) (k : ℕ) (t : ℚ) :
    diffProd ∅ x (k+1) t = 0 := by
  induction k generalizing t with
  | zero => rw [diffProd_succ]; simp [diffProd]
  | succ k ih => rw [diffProd_succ,ih,ih,sub_self]

theorem diffProd_nonneg (hx : ∀ i ∈ s, 0 < x i) (k : ℕ) {t : ℚ} (ht : 0 ≤ t) :
    0 ≤ diffProd s x k t := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [diffProd]
    | succ k => rw [diffProd_empty]
  | @insert i s hi ih =>
    cases k with
    | zero =>
      simp only [diffProd, Function.iterate_zero_apply]
      exact prod_nonneg fun j hj => add_nonneg (hx j hj).le ht
    | succ k =>
      rw [diffProd_insert hi]
      have h := hx i (mem_insert_self ..)
      have hu : ∀ j ∈ s, 0 < x j := fun j hj => hx j (mem_insert_of_mem hj)
      exact add_nonneg (mul_nonneg (by positivity) (ih hu _))
        (mul_nonneg (by positivity) (ih hu _))

theorem diffProd_mono (hx : ∀ i ∈ s, 0 < x i) (h : ∀ i ∈ s, x i ≤ y i)
    (k : ℕ) {t : ℚ} (ht : 0 ≤ t) : diffProd s x k t ≤ diffProd s y k t := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [diffProd]
    | succ k => rw [diffProd_empty,diffProd_empty]
  | @insert i s hi ih =>
    cases k with
    | zero =>
      simp only [diffProd, Function.iterate_zero_apply]
      exact prod_le_prod₀ (fun j hj => add_nonneg (hx j hj).le ht)
        (fun j hj => add_le_add_left (h j hj) t)
    | succ k =>
      rw [diffProd_insert hi,diffProd_insert hi]
      have h₁ := h i (mem_insert_self ..)
      have h₂ := (hx i (mem_insert_self ..)).trans_le h₁
      have hu : ∀ j ∈ s, 0 < x j := fun j hj => hx j (mem_insert_of_mem hj)
      have hv : ∀ j ∈ s, x j ≤ y j := fun j hj => h j (mem_insert_of_mem hj)
      exact add_le_add (mul_le_mul (by gcongr) (ih hu hv _) (diffProd_nonneg hu _ ht)
        (by positivity)) (mul_le_mul_of_nonneg_left (ih hu hv _) (by positivity))

private theorem pair_diff {j : ℕ} (x : ℕ → ℚ) (hij : i < j) (hj : j < n)
    (d : ℚ) (k : ℕ) (t : ℚ) :
    diffProd (range n) (moved x i j d) k t - diffProd (range n) x k t =
      d * (x i-x j-d) * diffProd (((range n).erase i).erase j) x k t := by
  induction k generalizing t with
  | zero =>
    simp only [diffProd, Function.iterate_zero_apply]
    rw [prod_two _ hij hj,prod_two (fun a => x a+t) hij hj,moved_i _ hij,moved_j _ hij]
    have h : (∏ a ∈ ((range n).erase i).erase j, (moved x i j d a+t)) =
        ∏ a ∈ ((range n).erase i).erase j, (x a+t) := by
      apply prod_congr rfl
      intro a ha
      obtain ⟨hj,hi⟩ := mem_erase.mp ha
      rw [moved_other _ (mem_erase.mp hi).1.symm hj.symm]
    rw [h]
    ring
  | succ k ih =>
    rw [diffProd_succ,diffProd_succ,diffProd_succ]
    linarith only [ih (t+1), ih t]

theorem diffProd_le (hx : Positive n x) (hy : AntitoneOn y (Set.Iio n))
    (h : Below n x y) (k : ℕ) :
    diffProd (range n) x k 0 ≤ diffProd (range n) y k 0 := by
  apply pooling (fun z => diffProd (range n) z k 0) _ _ hx hy h
  · intro u v hu huv
    exact diffProd_mono (fun j hj => hu j (mem_range.mp hj))
      (fun j hj => huv j (mem_range.mp hj)) _ le_rfl
  intro u hu i j hij hj d hd hs
  rw [← sub_nonneg, pair_diff u hij hj]
  exact mul_nonneg (mul_nonneg hd (by linarith only [hd,hs]))
    (diffProd_nonneg (fun a ha => hu a (mem_range.mp
      (mem_of_mem_erase (mem_of_mem_erase ha)))) _ le_rfl)

end LiebAll.Cycles.Width
