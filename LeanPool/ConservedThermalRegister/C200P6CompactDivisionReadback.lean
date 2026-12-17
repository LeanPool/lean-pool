/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200ColdBitDivision

/-! # storage and readout Compact Division Readback -/

@[expose] public section

namespace C200.Coding.InnerBits

private theorem normalSub_width_fee (b t : List Bool) (ht : t.length = b.length + 1) :
    (normalSub b t).1.length = b.length ∧
      (normalSub b t).2 = 6 * (b.length + 1) + 4 * (b.length + 2) :=
  by
  have h := plus_spec t ((b ++ [false]).map (!·)) true
  simp [ht] at h
  simp [normalSub, h.2.1, h.2.2]
  omega

/-- The native computation keeps the exact remainder width and charges one
base fee per dividend bit and another per true quotient bit. -/
theorem qr_width_fee (b a : List Bool) :
    (qr b a).r.length = b.length ∧
      (qr b a).pay = b.length + (a.length + (qr b a).q.count true) * (8 * b.length + 10) :=
  by
  induction a with
  | nil => simp [qr]
  | cons x xs ih =>
    let z := qr b xs
    have ht : (x :: z.r).length = b.length + 1 := by simp [z, ih.1]
    have hc : (compareWords b (x :: z.r) true).2 = 6 * (b.length + 1) :=
      by
      rw [(compareWords_spec b (x :: z.r) true).2, ht]
      simp
    change
      (qrStep b x z).r.length = b.length ∧
        (qrStep b x z).pay =
          b.length + ((x :: xs).length + (qrStep b x z).q.count true) * (8 * b.length + 10)
    by_cases h : (compareWords b (x :: z.r) true).1 = true
    · have hs := normalSub_width_fee b (x :: z.r) ht
      simp only [qrStep, h, ite_true, hs.1, true_and, List.length_cons, List.count_cons_self,
        hc, hs.2, show z.pay = _ from ih.2]
      ring
    · simp only [qrStep, ite_eq_right h, List.length_take, ht, min_eq_left (Nat.le_succ _),
        true_and, List.length_cons, List.count_cons_of_ne Bool.false_ne_true, hc,
        show z.pay = _ from ih.2]
      ring

private theorem value_append_false (b : List Bool) : value (b ++ [false]) = value b := by
  induction b with
  | nil => rfl
  | cons x xs ih => simp [value, ih]

private theorem value_zeros (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [value, List.replicate_succ, ih]

private theorem normalSub_value_zero (b t : List Bool) (hb : value b = 0) :
    value (normalSub b t).1 = value t % 2 ^ b.length :=
  by
  have hn := not_value (b ++ [false])
  simp only [value_append_false, hb, Nat.add_zero, List.length_append,
    List.length_singleton] at hn
  have hs := (plus_spec t ((b ++ [false]).map (!·)) true).1
  have hsum :
    value (plus t ((b ++ [false]).map (!·)) true).1 = value t + 2 ^ (b.length + 1) :=
    by
    simp only [Bool.toNat_true] at hs
    omega
  simp only [normalSub, mask_value, hsum, pow_succ, Nat.add_mul_mod_self_left]

/-- Zero denominator takes the subtraction branch every time, retaining the
dividend modulo the stored remainder width. This includes the empty divisor. -/
theorem qr_zero_data (b a : List Bool) (hb : value b = 0) :
    (qr b a).q = List.replicate a.length true ∧ value (qr b a).r = value a % 2 ^ b.length :=
  by
  induction a with
  | nil => simp [qr, value, value_zeros]
  | cons x xs ih =>
    let z := qr b xs
    have hz : (compareWords b (x :: z.r) true).1 = true :=
      by
      apply (compareWords_spec b (x :: z.r) true).1.mpr
      rw [hb]
      by_cases h : value (x :: z.r) = 0
      · exact Or.inr ⟨h.symm, rfl⟩
      · exact Or.inl (Nat.pos_of_ne_zero h)
    change
      (qrStep b x z).q = List.replicate (x :: xs).length true ∧
        value (qrStep b x z).r = value (x :: xs) % 2 ^ b.length
    simp only [qrStep, hz, ite_true, List.length_cons, List.replicate_succ, true_and,
      show z.q = _ from ih.1, normalSub_value_zero b _ hb, value,
      show value z.r = _ from ih.2]
    rw [Nat.add_mod x.toNat (2 * (value xs % 2 ^ b.length)), Nat.mul_mod_mod, ← Nat.add_mod]

private theorem word_roundTrip (a : List Bool) : word a.length (value a) = a := by
  induction a with
  | nil => rfl
  | cons x xs
    ih =>
    have digit : (x.toNat + 2 * value xs) % 2 = x.toNat := by cases x <;> simp
    have tail : (x.toNat + 2 * value xs) / 2 = value xs := by
      cases x with
      | false => simp
      | true => simp; omega
    simp only [List.length_cons, value, word, digit, tail, ih]
    cases x <;> rfl

private theorem word_width (w n : Nat) : (word w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [word, ih]

private theorem word_mod_value (w n : Nat) : value (word w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [word, value, Nat.mod_one]
  | succ w
    ih =>
    have digit : (decide (n % 2 = 1)).toNat = n % 2 :=
      by
      by_cases h : n % 2 = 1
      · simp [h]
      · simp [h]
        omega
    have a := Nat.mod_add_div n 2
    have b := Nat.mod_add_div (n / 2) (2 ^ w)
    have split : n = (n % 2 + 2 * ((n / 2) % 2 ^ w)) + (2 ^ w * 2) * (n / 2 / 2 ^ w) := by
      nlinarith only [a, b]
    have small : n % 2 + 2 * ((n / 2) % 2 ^ w) < 2 ^ w * 2 :=
      by
      have := Nat.mod_lt (n / 2) (Nat.two_pow_pos w)
      omega
    simp only [word, value, digit, ih, pow_succ]
    conv_rhs => rw [split]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

private theorem public_value (a : List Bool) : P6.Public.Routing.value a = value a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [P6.Public.Routing.value, value, ih]

private theorem public_bitsOf (w n : Nat) : P6.Public.Routing.bitsOf w n = word w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [P6.Public.Routing.bitsOf, word, ih]

/-- Exact replacement of the original data and work for arbitrary Boolean words.
The output uses the original fixed widths, including redundant high zeroes. -/
theorem qr_eq_public_divide (b a : List Bool) :
    ((qr b a).q, (qr b a).r, (qr b a).pay) = P6.Public.Routing.divide b a :=
  by
  let z := qr b a
  have hf := qr_width_fee b a
  change (z.q, z.r, z.pay) = _
  unfold P6.Public.Routing.divide
  simp only [public_value, public_bitsOf]
  have data :
    z.q =
        (if value b = 0 then List.replicate a.length true
        else word a.length (value a / value b)) ∧
      z.r = word b.length (value a % value b) :=
    by
    by_cases h : value b = 0
    · have hz := qr_zero_data b a h
      have hr : z.r = word b.length (value a) :=
        by
        have hw : z.r.length = (word b.length (value a)).length :=
          hf.1.trans (word_width ..).symm
        have hv : value z.r = value (word b.length (value a)) :=
          hz.2.trans (word_mod_value ..).symm
        calc
          z.r = word z.r.length (value z.r) := (word_roundTrip z.r).symm
          _ = word (word b.length (value a)).length (value (word b.length (value a))) := by
            rw [hw, hv]
          _ = word b.length (value a) := word_roundTrip _
      simpa [h] using And.intro hz.1 hr
    · have hb := Nat.pos_of_ne_zero h
      have hs := qr_ok b a hb
      have hv : value a = value z.r + value z.q * value b := hs.value.trans (Nat.add_comm ..)
      have hq : value a / value b = value z.q := by
        rw [hv, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hs.bound, zero_add]
      have hr : value a % value b = value z.r := by
        rw [hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs.bound]
      simp only [h, ite_false]
      constructor
      · rw [hq, ← hs.qwidth, word_roundTrip]
      · rw [hr, ← hs.rwidth, word_roundTrip]
  obtain ⟨hq, hr⟩ := data
  rw [← hq, ← hr, hf.2]

end C200.Coding.InnerBits
