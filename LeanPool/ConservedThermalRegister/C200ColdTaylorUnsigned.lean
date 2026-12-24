/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdSquareBits

/-! # Unreduced positive/negative accumulators for a bounded-register bit machine
Keep the two signs of the Taylor sum separately. We prove their sum is bounded, not
just their difference: cancellation cannot conceal a giant temporary. -/

@[expose] public section

namespace C200.Coding.Resource
/-- Unreduced coefficient, positive denominator, and the positive and negative parts
accumulated separately on the common denominator, prior to any cancellation. -/
structure FourNat where
  /-- The unsigned numerator of the current Taylor term. -/
  t : ℕ
  /-- The common denominator of the term and the partial sums. -/
  d : ℕ
  /-- The accumulated numerator for positive Taylor terms. -/
  pos : ℕ
  /-- The accumulated numerator for negative Taylor terms. -/
  neg : ℕ
/-- Positive or negative Taylor update; term and denominator always move forward together. -/
def FourNat.next (A B n : ℕ) (v : FourNat) : FourNat :=
  let l := B * (n + 1);
  let t := v.t * A
  ⟨t, v.d * l, v.pos * l + (if n % 2 = 0 then 0 else t),
    v.neg * l + (if n % 2 = 0 then t else 0)⟩
/-- Initial value represents coefficient one and sum one. -/
def fourStream (A B : ℕ) : ℕ → FourNat
  | 0 => ⟨1, 1, 1, 0⟩
  | n + 1 => (fourStream A B n).next A B n
/-- Exact correspondence even before reduction, which will also certify the difference
of the two final tape magnitudes. -/
theorem four_eq (A B j : ℕ) :
    let z := fourStream A B j;
    let r := taylorRegs A B j
    z.t = r.t ∧ z.d = r.d ∧ (z.pos : ℤ) - z.neg = r.s :=
  by
  induction j with
  | zero => norm_num [fourStream, taylorRegs]
  | succ j ih =>
    obtain ⟨t, d, s⟩ := ih
    dsimp only [fourStream, FourNat.next, taylorRegs, TaylorReg.next]
    rw [t, d, ← s]; split <;> push_cast <;> simp only [true_and] <;> ring
/-- In particular a correct Taylor accumulator does not use an arbitrarily large
positive component canceled by a similarly large negative component. -/
theorem four_sum_budget {A B : ℕ} (ab : A ≤ B) (j : ℕ) :
    let v := fourStream A B j
    v.t ≤ v.d ∧ v.pos + v.neg ≤ (j + 1) * v.d :=
  by
  induction j with
  | zero => norm_num [fourStream, taylorRegs]
  | succ j ih =>
    let v := fourStream A B j; let l := B * (j + 1); let t := v.t * A
    have base : A ≤ l := ab.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))
    have tb : t ≤ v.d * l := Nat.mul_le_mul ih.1 base
    have pb : (v.pos + v.neg) * l ≤ (j + 1) * v.d * l := Nat.mul_le_mul_right _ ih.2
    change
      t ≤ v.d * l ∧
        (v.pos * l + (if j % 2 = 0 then 0 else t)) +
            (v.neg * l + (if j % 2 = 0 then t else 0)) ≤
          (j + 1 + 1) * (v.d * l)
    refine ⟨tb, ?_⟩
    split <;> nlinarith only [pb, tb]
/-- Width budget is shared by all four *unsigned* data tapes, including both summands,
in a fixed W-bit implementation. Endpoints equal to a power of two are covered by an
extra bit in W. -/
theorem four_width {A B H S : ℕ} (ab : A ≤ B) (bp : 0 < B) (inp : B ≤ 2 ^ H) {j : ℕ}
    (lim : j ≤ S) :
    let v := fourStream A B j;
    let W := S * (H + S) + (S + 2)
    v.t < 2 ^ W ∧ v.d < 2 ^ W ∧ v.pos < 2 ^ W ∧ v.neg < 2 ^ W :=
  by
  let v := fourStream A B j
  have deq : v.d = B ^ j * j.factorial :=
    (four_eq A B j).2.1.trans (taylorRegs_magnitudes A B j).2
  have ij : j ≤ 2 ^ S := lim.trans (Nat.lt_two_pow_self (n := S)).le
  have D : v.d ≤ 2 ^ (S * (H + S)) := by
    rw [deq]
    calc
      _ ≤ (2 ^ H) ^ j * (2 ^ S) ^ j :=
        Nat.mul_le_mul (Nat.pow_le_pow_left inp _)
          ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left ij _))
      _ = 2 ^ (j * (H + S)) := by rw [← mul_pow, ← pow_add, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ lim)
  obtain ⟨t, sm⟩ := four_sum_budget ab j
  have ji : j + 1 < 2 ^ (S + 2) :=
    by
    have : (0 : ℕ) < 2 ^ S := by positivity
    rw [pow_add]; norm_num; omega
  have dd : 0 < v.d := by rw [deq]; positivity
  have all : (j + 1) * v.d < 2 ^ (S * (H + S) + (S + 2)) :=
    by
    rw [pow_add, Nat.mul_comm (2 ^ (S * (H + S)))]
    exact Nat.mul_lt_mul_of_lt_of_le ji D (dd.trans_le D)
  have d : v.d ≤ (j + 1) * v.d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact
    ⟨t.trans_lt (d.trans_lt all), d.trans_lt all,
      (Nat.le_add_right ..).trans_lt (sm.trans_lt all),
      (Nat.le_add_left ..).trans_lt (sm.trans_lt all)⟩
end C200.Coding.Resource
