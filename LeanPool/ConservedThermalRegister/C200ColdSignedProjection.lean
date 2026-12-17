/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdTaylorCircuit

/-! # From signed Taylor accumulators to a nonnegative endpoint on actual bit words
Clamped unsigned subtraction, minimum selection, left zero-padding (a shift) and
the Euclidean quotient use only the previously audited structural operations. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- Only redundant upper zeros are inserted; input of width at most w is never trimmed. -/
def padRight (w : ℕ) (a : List Bool) : List Bool :=
  a ++ List.replicate (w - a.length) false
private theorem padRight_val (w : ℕ) (a : List Bool) : value (padRight w a) = value a := by
  simp [padRight, value_append, value_replicate_false]
/-- Form max(A-B,0), preserving little-endian order, via a genuine compare and
conditional two's complement addition rather than an integer subtraction oracle. -/
def clampTape (w : ℕ) (a b : List Bool) : List Bool × ℕ :=
  let c := compareWords a b true
  if c.1 then ([], c.2 + 2 * (w + 1))
  else
    let t := plus a ((padRight w b).map (!·)) true
    (t.1.take w, c.2 + t.2 + 4 * (w + 1))
theorem clampTape_ok {a b : List Bool} {w : ℕ} (aw : a.length ≤ w) (bw : b.length ≤ w) :
    value (clampTape w a b).1 = value a - value b ∧
      (clampTape w a b).1.length ≤ w ∧ (clampTape w a b).2 ≤ 16 * (w + 1) :=
  by
  have c := compareWords_spec a b true
  have cg : (compareWords a b true).2 ≤ 6 * w := by
    rw [c.2]
    exact Nat.mul_le_mul_left _ (max_le aw bw)
  have fit : value a < 2 ^ w := (value_fits a).trans_le (Nat.pow_le_pow_right (by decide) aw)
  by_cases e : (compareWords a b true).1 = true
  · have le : value a ≤ value b := (c.1.mp e).elim Nat.le_of_lt (fun h => h.1.le)
    simp only [clampTape, e, ite_true, value, List.length_nil, Nat.zero_le,
      Nat.sub_eq_zero_of_le le, true_and];
    omega
  · have low : value b ≤ value a := le_of_not_gt (fun h => e (c.1.mpr (Or.inl h)))
    have pw : (padRight w b).length = w := by simp [padRight]; omega
    have sub := not_value (padRight w b); rw [padRight_val, pw] at sub
    let t := plus a ((padRight w b).map (!·)) true
    have p := plus_spec a ((padRight w b).map (!·)) true
    have eq : value t.1 = value a - value b + 2 ^ w :=
      by
      have h := p.1
      change value t.1 = value a + value ((padRight w b).map (!·)) + 1 at h
      omega
    have pay : t.2 ≤ 6 * w := by
      rw [show t.2 = _ from p.2.2, List.length_map, pw, max_eq_right aw]
    simp only [clampTape, e]
    change value (t.1.take w) = _ ∧ (t.1.take w).length ≤ w ∧ _ ≤ _
    rw [mask_value, eq, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : value a - value b < 2 ^ w)]
    exact ⟨rfl, by simp, by change (compareWords a b true).2 + t.2 + 4 * (w + 1) ≤ _; omega⟩
/-- Remainder-aware ceiling costs at most one increment of the actual binary quotient. -/
theorem ceil_from_rem (n d : ℕ) (hp : 0 < d) :
    (n + d - 1) / d = n / d + (if n % d = 0 then 0 else 1) :=
  by
  have ev := Nat.mod_add_div n d; have small := Nat.mod_lt n hp
  have eq : n + d - 1 = (n % d + d - 1) + d * (n / d) := by omega
  rw [eq, Nat.add_mul_div_left _ _ hp, Nat.add_comm _ (n / d)]
  congr 1
  by_cases z : n % d = 0
  · simp only [z, ite_true, zero_add]; exact Nat.div_eq_of_lt (by omega)
  · rw [ite_eq_right z, show n % d + d - 1 = (n % d - 1) + d by omega, Nat.add_div_right _ hp,
      Nat.div_eq_of_lt (by omega : n % d - 1 < d)]
end C200.Coding.InnerBits
