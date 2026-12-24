/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Box

/-!
# An unsigned representation of signed endpoints

An offset `s` encodes the interval from `s-l` to `h-s`. The update uses
natural-number arithmetic, including a correction in the numerator of
each quotient for outward rounding. All identities with the signed
representation are exact.
-/

public section

namespace Lieb.Tableau
namespace Machine

/-- An unsigned fixed-point interval with a shared translation used by the fast recurrence. -/
structure Wide where
  /-- The shared translation of the signed endpoints. -/
  s : ℕ
  /-- The lower magnitude offset used to recover the signed lower endpoint. -/
  l : ℕ
  /-- The upper magnitude offset used to recover the signed upper endpoint. -/
  h : ℕ

namespace Wide

/-- Converts the translated natural data back to a signed interval. -/
@[expose] def decode (a : Wide) : Box := ⟨(a.s : ℤ) - a.l, (a.h : ℤ) - a.s⟩

/-- Encodes a signed interval in the translated natural representation. -/
@[expose] def embed (a : Box) : Wide :=
  let s := a.lo.toNat + (-a.hi).toNat
  ⟨s, s - a.lo.toNat + (-a.lo).toNat, s - (-a.hi).toNat + a.hi.toNat⟩

/-- Adds intervals by adding the translations and corresponding endpoint offsets. -/
@[expose] def add (a b : Wide) : Wide := ⟨a.s+b.s,a.l+b.l,a.h+b.h⟩

/-- Negates an interval by swapping the lower and upper offsets. -/
@[expose] def neg (a : Wide) : Wide := ⟨a.s,a.h,a.l⟩

/-- Forms the interval difference by adding the reversed endpoint offsets. -/
@[expose] def sub (a b : Wide) : Wide := ⟨a.s+b.s,a.l+b.h,a.h+b.l⟩

/-- Scales all three parts of the interval by a natural number. -/
@[expose] def times (m : ℕ) (a : Wide) : Wide := ⟨m*a.s,m*a.l,m*a.h⟩

/-- Rounds one endpoint offset outward when dividing by a bounded positive denominator. -/
@[expose] def quotient (x s l h : ℕ) : ℕ :=
  let d := if s < x then l else h
  (x+(d-1)*(s+1))/d

/-- The translated interval enclosure for division by a denominator in the supplied bounds. -/
@[expose] def divide (a : Wide) (l h : ℕ) : Wide := ⟨a.s,quotient a.l a.s l h,quotient a.h a.s l h⟩

/-- The exact zero interval in the translated representation. -/
@[expose] def zero : Wide := ⟨0,0,0⟩

/-- The translated enclosure of a finite sum of intervals. -/
@[expose] def sum : ℕ → (ℕ → Wide) → Wide
  | 0, _ => zero
  | m+1, f => add (sum m f) (f m)
theorem floor_eq (x s d : ℕ) (hd : 0 < d) :
    ((s : ℤ) - x) / d = (s : ℤ) - ((x+(d-1)*(s+1))/d : ℕ) := by
  let y := x+(d-1)*(s+1)
  have h1 : ((y / d : ℕ) : ℤ) * d ≤ y := by exact_mod_cast Nat.div_mul_le_self y d
  have h2 : (y : ℤ) < ((y / d : ℕ) : ℤ) * d + d := by exact_mod_cast Nat.lt_div_mul_add (a := y) hd
  have hy : (y : ℤ) = x + ((d : ℤ)-1)*(s+1) := by
    unfold y
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
  change _ = (s : ℤ) - ((y/d : ℕ) : ℤ)
  rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast hd)]
  constructor <;> linarith only [h1, h2, hy]

theorem quotient_eq (x s l h : ℕ) (hl : 0 < l) (hh : 0 < h) :
    (s : ℤ) - quotient x s l h = Box.floorDiv l h ((s : ℤ) - x) := by
  unfold quotient Box.floorDiv
  simp only [sub_neg, Nat.cast_lt]
  split
  · exact (floor_eq x s l hl).symm
  · exact (floor_eq x s h hh).symm

theorem decode_divide (a : Wide) (l h : ℕ) (hl : 0 < l) (hh : 0 < h) :
    decode (divide a l h) = Box.divide l h (decode a) := by
  simp only [divide, decode, Box.divide, neg_sub, quotient_eq _ _ _ _ hl hh]
  rw [← neg_sub (a.s : ℤ) (quotient a.h a.s l h), quotient_eq _ _ _ _ hl hh]


@[simp] theorem decode_embed (a : Box) : decode (embed a) = a := by
  cases a
  simp only [decode, embed]
  congr 1 <;> omega

@[simp] theorem decode_zero : decode zero = Box.zero := rfl

@[simp] theorem decode_add (a b : Wide) :
    decode (add a b) = (decode a).add (decode b) := by
  simp only [decode, add, Box.add, Nat.cast_add]
  congr 1 <;> omega

@[simp] theorem decode_sub (a b : Wide) :
    decode (sub a b) = (decode a).sub (decode b) := by
  simp only [decode, sub, Box.sub, Box.add, Box.neg, Nat.cast_add]
  congr 1 <;> omega

@[simp] theorem decode_neg (a : Wide) : decode (neg a) = (decode a).neg := by
  simp only [decode, neg, Box.neg, neg_sub]

@[simp] theorem decode_times (m : ℕ) (a : Wide) :
    decode (times m a) = Box.times m (decode a) := by
  simp only [decode, times, Box.times, Nat.cast_mul, mul_sub]

theorem decode_sum (m : ℕ) (f : ℕ → Wide) :
    decode (sum m f) = Box.sum m fun j => decode (f j) := by
  induction m with
  | zero => exact decode_zero
  | succ m ih => rw [sum, Box.sum, decode_add, ih]

end Wide
end Machine

end Lieb.Tableau
