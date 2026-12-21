/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdSignedProjection
public import LeanPool.ConservedThermalRegister.C200SymbolMaps

/-! # Metered inverse rank and lookup through a retained bitmap
There is no filtered-list or finite-set membership oracle: the branch input is the actual
bitmap bit and the counter is a physical little endian word. -/

@[expose] public section

namespace C200.Coding.InnerBits.Maps
/-- Explicit boolean bit equality with Boolean comparison and reduction in each position. -/
def eqBits : List Bool → List Bool → Bool × ℕ
  | [], [] => (true, 1)
  | [], _ :: _ | _ :: _, [] => (false, 1)
  | a :: as, b :: bs =>
    let r := eqBits as bs;
    (a == b && r.1, r.2 + 3)
/-- Each two-word equality query uses at most three elementary gates per coordinate. -/
theorem eqBits_spec (a b : List Bool) :
    (eqBits a b).1 = decide (a = b) ∧ (eqBits a b).2 ≤ 3 * a.length + 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqBits]
  | cons k as ih =>
    cases b with
    | nil => simp [eqBits]
    | cons j bs =>
      obtain ⟨e, c⟩ := ih bs
      simp only [eqBits, e, List.length_cons]
      constructor
      · by_cases h : k = j <;> simp [h]
      · omega
/-- A true retained bit adds one to the physical rank counter. An encountered retained
matching key terminates at zero, as in the stable native idxOf recursion. -/
def rank {V : Type} (h : ℕ) (flag : V → Bool) (check : V → Bool × ℕ) : List V → EndpointWord
  | [] => ⟨[], 1⟩
  | i :: is =>
    let ck := check i
    if flag i && ck.1 then ⟨[], ck.2 + 3⟩
    else
      let r := rank h flag check is
      let a := plus [flag i] r.bits false
      ⟨a.1.take h, ck.2 + r.pay + a.2 + 2 * h + 3⟩
/-- The returned binary counter is the actual rank in the *retained* list; if the key is
absent it is exactly the retained length, as required by the decoder's default rule. -/
theorem rank_ok {V : Type} [DecidableEq V] [BEq V] [LawfulBEq V] (key : V) (flag : V → Bool)
    (check : V → Bool × ℕ) (h c : ℕ) (hp : 0 < h) (sem : ∀ i, (check i).1 = decide (i = key))
    (cost : ∀ i, (check i).2 ≤ c) (is : List V) (fits : is.length < 2 ^ h) :
    let r := rank h flag check is
    value r.bits = (is.filter flag).idxOf key ∧
      r.bits.length ≤ h ∧ r.pay ≤ 1 + is.length * (c + 8 * h + 3) :=
  by
  induction is with
  | nil => simp [rank, value]
  | cons i is
    ih =>
    have len : is.length < 2 ^ h := by simp only [List.length_cons] at fits; omega
    obtain ⟨val', wid, pc⟩ := ih len
    let r := rank h flag check is
    have pad : (plus [flag i] r.bits false).2 ≤ 6 * h := by
      rw [(plus_spec ..).2.2]
      apply Nat.mul_le_mul_left; exact max_le hp wid
    have v := (plus_spec [flag i] r.bits false).1
    change value (plus [flag i] r.bits false).1 = value [flag i] + value r.bits + 0 at v
    have cnt : (is.filter flag).idxOf key ≤ is.length :=
      (List.idxOf_le_length).trans (List.length_filter_le ..)
    have aff : 0 + (is.filter flag).idxOf key + 1 < 2 ^ h := by
      simp only [List.length_cons] at fits; omega
    have ck := cost i
    by_cases f : flag i = true
    · by_cases same : i = key
      · subst i;
        simpa [rank, f, sem, value, List.idxOf_cons_self, Nat.add_mul] using
          (show (check key).2 + 3 ≤ 1 + (is.length + 1) * (c + 8 * h + 3) by
            nlinarith only [ck, Nat.zero_le (is.length * (c + 8 * h + 3))])
      · have no : (flag i && (check i).1) = false := by simp [f, sem, same]
        simp only [rank, no, Bool.false_eq_true, ite_false, List.filter_cons_of_pos f,
          List.idxOf_cons_ne _ same, List.length_cons, mask_value]
        rw [show value (plus [flag i] r.bits false).1 = _ from v,
          show value r.bits = _ from val']
        have a1 : value [flag i] = 1 := by simp [f, value]
        rw [a1, Nat.add_zero, Nat.one_add, Nat.mod_eq_of_lt (by omega)]
        exact ⟨rfl, List.length_take_le .., by dsimp only [r] at pad; rw [Nat.add_mul]; omega⟩
    · have no : (flag i && (check i).1) = false := by simp [Bool.eq_false_iff.mpr f]
      simp only [rank, no, Bool.false_eq_true, ite_false, List.filter_cons_of_neg f,
        List.length_cons, mask_value]
      rw [show value (plus [flag i] r.bits false).1 = _ from v,
        show value r.bits = _ from val']
      have a0 : value [flag i] = 0 := by simp [Bool.eq_false_iff.mpr f, value]
      rw [a0, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt (cnt.trans_lt len)]
      exact ⟨rfl, List.length_take_le .., by dsimp only [r] at pad; rw [Nat.add_mul]; omega⟩
end C200.Coding.InnerBits.Maps
