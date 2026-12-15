/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Dyadic

/-! # Powers in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
variable {G : Type} (L : Local G)

open Classical in
/-- A word consisting of repeated copies of one generator or its inverse. -/
def block (u : G) (k : ℤ) := List.replicate k.natAbs (if 0 ≤ k then u else L.inv u)
open Classical in
/-- Evaluate the word for an integer power using the totalized product. -/
def zpower (u : G) (k : ℤ) := L.val (L.block u k)

@[simp] theorem block_nat (x : G) (n : ℕ) :
    L.block x n = List.replicate n x := by simp [block]
@[simp] theorem block_neg_nat (x : G) (n : ℕ) :
    L.block x (-(n : ℤ)) = List.replicate n (L.inv x) := by
  cases n with
  | zero => simp [block]
  | succ n => rw [block, Int.natAbs_neg, Int.natAbs_natCast, ite_eq_right (by omega)]
@[simp] theorem zpower_zero (x : G) : L.zpower x 0 = L.e := rfl
@[simp] theorem zpower_one (x : G) : L.zpower x 1 = x := L.total_eq (L.right _)

open Classical in
theorem zpower_nat_step (x : G) (n : ℕ) :
    L.zpower x (n + 1) = L.total x (L.zpower x n) := by
  rw [← Int.natCast_succ, zpower, zpower, block_nat, block_nat, List.replicate_succ]
  rfl

open Classical in
theorem zpower_neg_step (x : G) (n : ℕ) :
    L.zpower x (-↑n - 1) = L.total (L.inv x) (L.zpower x (-↑n)) := by
  rw [show - (n : ℤ) - 1 = -↑(n + 1 : ℕ) by omega, zpower, zpower, block_neg_nat, block_neg_nat,
    List.replicate_succ]
  rfl

namespace Chart
variable {L} (C : Chart L)

open Classical in
/-- The cost of an integer power when each letter has the cost of the generator. -/
def bill (u : G) (k : ℤ) := |(k : ℝ)| * C.d u

open Classical in
theorem bill_nn (u : G) (k : ℤ) : 0 ≤ C.bill u k := mul_nonneg (abs_nonneg _) (C.nn _)
@[simp] theorem bill_nat (u : G) (n : ℕ) : C.bill u n = n * C.d u := by simp [bill]
@[simp] theorem bill_neg (u : G) (k : ℤ) : C.bill u (-k) = C.bill u k := by simp [bill]
@[simp] theorem bill_zero (u : G) : C.bill u 0 = 0 := by simp [bill]
@[simp] theorem bill_one (u : G) : C.bill u 1 = C.d u := by simp [bill]

open Classical in
theorem bill_add (u : G) (k l : ℤ) : C.bill u (k + l) ≤ C.bill u k + C.bill u l := by
  simp only [bill, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (C.nn _)

open Classical in
theorem bill_ge {k : ℤ} (ne : k ≠ 0) (u : G) : C.d u ≤ C.bill u k := by
  have b : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ne
  rw [Nat.cast_natAbs, Int.cast_abs] at b
  exact le_mul_of_one_le_left (C.nn _) b

@[simp] theorem cost_block (u : G) (k : ℤ) : weightSum C.d (L.block u k) = C.bill u k := by
  rw [block, weightSum_replicate, Nat.cast_natAbs, Int.cast_abs, bill]
  split <;> simp [C.inv]

open Classical in
theorem power_le {u : G} {k : ℤ} (le : C.bill u k ≤ 1) :
    C.d (L.zpower u k) ≤ 2 * C.bill u k := by
  have hs := C.short (L.block u k) (by rwa [cost_block])
  rw [cost_block] at hs
  exact hs

open Classical in
theorem power_ge {u : G} {k : ℤ} (le : C.bill u k ≤ 1) :
    99 / 100 * C.bill u k ≤ C.d (L.zpower u k) := by
  have e : (k.natAbs : ℝ) * C.d (if 0 ≤ k then u else L.inv u) = C.bill u k := by
    rw [Nat.cast_natAbs, Int.cast_abs, bill]
    split <;> simp [C.inv]
  rw [← e, ← mul_assoc]
  exact C.power_lower _ _ (e.le.trans le)

open Classical in
theorem power_succ (u : G) (k : ℤ) (le : C.d u + C.bill u k ≤ 1 / 5) :
    L.zpower u (1 + k) = L.total u (L.zpower u k) := by
  cases k with
  | ofNat n => rw [add_comm]; exact L.zpower_nat_step u n
  | negSucc n =>
    have e : (Int.negSucc n) = -(n : ℤ) - 1 := by omega
    rw [e, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega, L.zpower_neg_step]
    rw [Int.negSucc_eq, ← Int.natCast_succ, C.bill_neg, C.bill_nat, Nat.cast_succ] at le
    have d := C.nn u
    have b := C.power_le (u := u) (k := -(n : ℤ)) (by rw [bill_neg, bill_nat]; nlinarith)
    rw [bill_neg, bill_nat] at b
    rw [← C.assoc (by rw [C.inv]; nlinarith), L.total_eq (L.rightInv _), L.total_eq (L.left _)]

open Classical in
theorem power_pred (u : G) (k : ℤ) (le : C.d u + C.bill u k ≤ 1 / 5) :
    L.zpower u (-1 + k) = L.total (L.inv u) (L.zpower u k) := by
  by_cases a : k ≤ 0
  · obtain ⟨n, e⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    rw [e, show - 1+ -(n : ℤ) = -↑n - 1 by omega, L.zpower_neg_step]
  obtain ⟨n, e⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
  rw [e, show - 1 + ((n : ℤ) + 1) = (n : ℤ) by omega, L.zpower_nat_step]
  rw [e, ← Int.natCast_succ, bill_nat, Nat.cast_succ] at le
  have d := C.nn u
  have b := C.power_le (u := u) (k := n) (by rw [bill_nat]; nlinarith)
  rw [bill_nat] at b
  rw [C.left_undo (by nlinarith)]

open Classical in
theorem power_add {u : G} {k l : ℤ} (le : C.bill u k + C.bill u l ≤ 1 / 5) :
    L.total (L.zpower u k) (L.zpower u l) = L.zpower u (k + l) := by
  have d := C.nn u
  have a := C.bill_nn u l
  have b := C.power_le (u := u) (k := l) (by linarith [C.bill_nn u k])
  induction k using Int.induction_on with
  | zero => rw [zpower_zero, L.total_eq (L.left _), zero_add]
  | succ n ih =>
    have e : C.bill u (↑n + 1) = C.bill u n + C.d u := by
      rw [← Int.natCast_succ, bill_nat, bill_nat, Nat.cast_succ]; ring
    rw [e] at le
    have r := C.power_le (u := u) (k := n) (by linarith)
    rw [zpower_nat_step, C.assoc (by linarith [C.bill_nn u n]), ih (by linarith),
      show (n : ℤ) + 1 + l = 1 + (n + l) by omega,
      C.power_succ u _ (by linarith [C.bill_add u n l])]
  | pred n ih =>
    have e : C.bill u (-↑n - 1) = C.bill u (-↑n) + C.d u := by
      rw [show - (n : ℤ) - 1 = -↑(n + 1 : ℕ) by omega, bill_neg, bill_neg, bill_nat, bill_nat,
        Nat.cast_succ]
      ring
    rw [e] at le
    have r := C.power_le (u := u) (k := -(n : ℤ)) (by linarith)
    rw [zpower_neg_step, C.assoc (by rw [C.inv]; linarith [C.bill_nn u (-↑n)]), ih (by linarith),
      show - (n : ℤ) - 1 + l = -1 + (-↑n + l) by omega,
      C.power_pred u _ (by linarith [C.bill_add u (-↑n) l])]

open Classical in
theorem power_neg {u : G} {k : ℤ} (le : C.bill u k ≤ 1 / 10) :
    L.inv (L.zpower u k) = L.zpower u (-k) := by
  have p := C.power_le (le.trans (by norm_num))
  have b := C.power_le (u := u) (k := -k) (by rw [bill_neg]; linarith)
  rw [bill_neg] at b
  have m := C.binary (x := L.zpower u (-k)) (y := L.zpower u k) (by linarith)
  rw [C.power_add (by rw [bill_neg]; linarith), neg_add_cancel, zpower_zero] at m
  exact inverse_of_left m

end Chart
end BGT.Local
