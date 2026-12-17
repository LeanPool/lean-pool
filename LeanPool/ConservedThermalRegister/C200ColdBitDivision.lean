/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BitCompare

/-! # Long division as an actual quadratic-size Boolean computation
Inputs are little-endian words. Working from the high digit down, every remainder is
a fixed-width word; comparison, conditional complement-add subtraction, and masking
use the actual adder and comparator from the native C200 inner machine. -/

@[expose] public section

namespace C200.Coding.InnerBits
/-- A quotient, a remainder, and number of Boolean/structural operations charged. -/
structure QR where
  /-- The quotient word returned by binary division. -/
  q : List Bool
  /-- The remainder word returned by binary division. -/
  r : List Bool
  /-- The Boolean and structural work charged for this division. -/
  pay : ℕ

/-- Complement-and-carry subtraction for a partial remainder, discarding padding. -/
def normalSub (b t : List Bool) : List Bool × ℕ :=
  let a := plus t ((b ++ [false]).map (!·)) true
  (a.1.take b.length, a.2 + 4 * (b.length + 2))
private theorem normalSub_spec (b t : List Bool) (width : t.length = b.length + 1)
    (lower : value b ≤ value t) (upper : value t < 2 * value b) :
    value (normalSub b t).1 = value t - value b ∧
      (normalSub b t).1.length = b.length ∧
        (normalSub b t).2 = 6 * (b.length + 1) + 4 * (b.length + 2) :=
  by
  let p := plus t ((b ++ [false]).map (!·)) true
  have vv := plus_spec t ((b ++ [false]).map (!·)) true
  have vc := vv.1
  change value p.1 = value t + value ((b ++ [false]).map (!·)) + 1 at vc
  have minus := not_value (b ++ [false])
  have app : value (b ++ [false]) = value b := by simp [value_append, value]
  rw [app] at minus
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at minus
  have v : value p.1 = value t - value b + 2 ^ (b.length + 1) := by omega
  have pl : p.1.length = b.length + 2 := by simpa [p, width] using vv.2.1
  have pay : p.2 = 6 * (b.length + 1) := by simpa [p, width] using vv.2.2
  change value (p.1.take b.length) = _ ∧ (p.1.take b.length).length = _ ∧ p.2 + _ = _
  rw [mask_value, v, pow_succ, Nat.add_mul_mod_self_left, List.length_take, pl, pay]
  have fit := value_fits b
  rw [Nat.mod_eq_of_lt (by omega : value t - value b < 2 ^ b.length)]
  simp
/-- One most-significant-first partial-remainder update; the branch test is the actual
Boolean comparison of b with 2r+x, never a Nat division or value-to-value comparison. -/
def qrStep (b : List Bool) (x : Bool) (z : QR) : QR :=
  let t := x :: z.r
  let c := compareWords b t true
  if c.1 then
    let a := normalSub b t
    ⟨true :: z.q, a.1, z.pay + c.2 + a.2⟩
  else ⟨false :: z.q, t.take b.length, z.pay + c.2 + 2 * (b.length + 2)⟩
/-- Univariate recursion on the high suffix of the dividend. -/
def qr (b : List Bool) : List Bool → QR
  | [] => ⟨[], List.replicate b.length false, b.length⟩
  | x :: xs => qrStep b x (qr b xs)
/-- Bounded quotient and remainder invariant, including gate and stored-width accounting. -/
structure QR.Ok (z : QR) (b a : List Bool) : Prop where
  value : InnerBits.value a = InnerBits.value z.q * InnerBits.value b + InnerBits.value z.r
  bound : InnerBits.value z.r < InnerBits.value b
  qwidth : z.q.length = a.length
  rwidth : z.r.length = b.length
  work : z.pay ≤ b.length + a.length * (16 * (b.length + 2))
private theorem qrStep_ok (b xs : List Bool) (x : Bool) (z : QR) (ok : z.Ok b xs) :
    (qrStep b x z).Ok b (x :: xs) :=
  by
  have st : value (x :: z.r) = x.toNat + 2 * value z.r := rfl
  have small : value (x :: z.r) < 2 * value b := by
    rw [st]; have h := ok.bound
    cases x <;> simp <;> omega
  have tw : (x :: z.r).length = b.length + 1 := by rw [List.length_cons, ok.rwidth]
  have cmp := compareWords_spec b (x :: z.r) true
  have cc : (compareWords b (x :: z.r) true).2 = 6 * (b.length + 1) := by rw [cmp.2, tw]; simp
  by_cases e : (compareWords b (x :: z.r) true).1 = true
  · have lower : value b ≤ value (x :: z.r) := by have := cmp.1.mp e; omega
    have sub := normalSub_spec b (x :: z.r) tw lower small
    simp only [qrStep, e, ite_true]
    constructor
    · change
        x.toNat + 2 * value xs =
          (1 + 2 * value z.q) * value b + value (normalSub b (x :: z.r)).1
      rw [ok.value, sub.1]
      have cancel := Nat.sub_add_cancel lower
      rw [st] at cancel ⊢
      nlinarith only [cancel]
    · change value (normalSub b (x :: z.r)).1 < value b; rw [sub.1]; omega
    · change z.q.length + 1 = xs.length + 1; rw [ok.qwidth]
    · exact sub.2.1
    · change
        z.pay + (compareWords b (x :: z.r) true).2 + (normalSub b (x :: z.r)).2 ≤
          b.length + (xs.length + 1) * (16 * (b.length + 2))
      rw [cc, sub.2.2]
      nlinarith only [ok.work]
  · have low : value (x :: z.r) < value b :=
      lt_of_not_ge
        (fun hb => e (cmp.1.mpr ((lt_or_eq_of_le hb).elim Or.inl fun v => Or.inr ⟨v, rfl⟩)))
    have rem : value ((x :: z.r).take b.length) = value (x :: z.r) := by
      rw [mask_value]
      exact Nat.mod_eq_of_lt (low.trans (value_fits b))
    simp only [qrStep, e]
    constructor
    · change
        x.toNat + 2 * value xs =
          (0 + 2 * value z.q) * value b + value ((x :: z.r).take b.length)
      rw [rem, ok.value, st]; ring
    · change value ((x :: z.r).take b.length) < value b; rw [rem]; exact low
    · change z.q.length + 1 = xs.length + 1; rw [ok.qwidth]
    · change ((x :: z.r).take b.length).length = b.length; rw [List.length_take, tw]; simp
    · change
        z.pay + (compareWords b (x :: z.r) true).2 + 2 * (b.length + 2) ≤
          b.length + (xs.length + 1) * (16 * (b.length + 2))
      rw [cc]; nlinarith only [ok.work]
/-- Every execution returns the true Euclidean q and r at quadratic bit cost. -/
theorem qr_ok (b a : List Bool) (bp : 0 < value b) : (qr b a).Ok b a := by
  induction a with
  | nil => constructor <;> simp [qr, value, value_replicate_false, bp]
  | cons x xs ih => exact qrStep_ok b xs x _ ih
end C200.Coding.InnerBits
