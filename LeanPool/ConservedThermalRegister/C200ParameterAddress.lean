/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdStraightLine

/-! # The native rational parameter-box address as signed-magnitude circuits
Cross-multiply the original rational inputs, compute both signed deviations, and feed
a non-reduced exponent directly to the fixed-point exponential kernel. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- Input words for site, two location endpoints and one positive temperature. -/
inductive PKey where
  | zp
  | zn
  | lp
  | ln
  | up
  | un
  | ld
  | ud
  | tn
  | td
namespace Parameter
open PKey
/-- Bit expressions over the input keys of the parameter circuit. -/
abbrev E :=
  BExpr PKey
/-- Read one parameter input key as a bit expression. -/
abbrev arg : PKey → E :=
  BExpr.arg
/-- Form the binary addition node of a parameter expression. -/
abbrev add : E → E → E :=
  BExpr.bin .plus
/-- Form the binary multiplication node of a parameter expression. -/
abbrev mul : E → E → E :=
  BExpr.bin .times
/-- Form the truncated subtraction node of a parameter expression. -/
abbrev cut : E → E → E :=
  BExpr.bin .cut
/-- Form the maximum node of a parameter expression. -/
abbrev mx : E → E → E :=
  BExpr.bin .max
/-- Canonical input wires from the rational parameter name. No derived rational normalization.
-/
def inputs (B : Box) (z : ℤ) (t : ℚ) : PKey → ℕ
  | zp => z.toNat
  | zn => (-z).toNat
  | lp => B.low.num.toNat
  | ln => (-B.low.num).toNat
  | up => B.high.num.toNat
  | un => (-B.high.num).toNat
  | ld => B.low.den
  | ud => B.high.den
  | tn => t.num.natAbs
  | td => t.den
/-- The shared common denominator of the two location endpoints. -/
def scale : E :=
  mul (arg ld) (arg ud)
/-- Positive arm of the signed difference between an endpoint and the lattice site. -/
def left (hi : Bool) : E :=
  add (if hi then mul (arg up) (arg ld) else mul (arg lp) (arg ud)) (mul (arg zn) scale)
/-- Negative arm of the same signed difference. -/
def right (hi : Bool) : E :=
  add (if hi then mul (arg un) (arg ld) else mul (arg ln) (arg ud)) (mul (arg zp) scale)
/-- Positive and negative parts obtained with natural truncated subtraction. -/
def part (hi neg : Bool) : E :=
  if neg then cut (right hi) (left hi) else cut (left hi) (right hi)
/-- Scaled distance at the near or far end of the parameter interval. -/
def distance (far : Bool) : E :=
  if far then
    mx (add (part false false) (part false true)) (add (part true false) (part true true))
  else mx (part false false) (part true true)
/-- Raw unsigned numerator of a squared, inverse-temperature weighted abscissa. -/
def numerator (far : Bool) : E :=
  mul (mul (distance far) (distance far)) (arg td)
/-- Raw positive denominator of the same abscissa. -/
def denominator : E :=
  mul (add .one .one) (mul (mul scale scale) (arg tn))
private theorem split_cast (a : ℤ) : ((a.toNat : ℕ) : ℚ) - ((-a).toNat : ℕ) = a := by
  exact_mod_cast (show (a.toNat : ℤ) - (-a).toNat = a by omega)
private theorem num_field (a : ℚ) : (a.num : ℚ) = a * a.den :=
  (div_eq_iff (by exact_mod_cast a.den_nz)).mp a.num_div_den
private theorem signed_arm (B : Box) (z : ℤ) (t : ℚ) (hi : Bool) :
    let f := inputs B z t;
    let D : ℚ := (B.low.den : ℚ) * B.high.den
    ((BExpr.eval f (left hi) : ℕ) : ℚ) - (BExpr.eval f (right hi) : ℕ) =
      ((if hi then B.high else B.low) - (z : ℚ)) * D :=
  by
  dsimp only
  cases hi <;>
    simp only [left, right, BExpr.eval, inputs, scale, Bool.false_eq_true, ite_false,
      ite_true, Nat.cast_add, Nat.cast_mul]
  · calc
      _ =
          ((B.low.num.toNat : ℚ) - ((-B.low.num).toNat : ℕ)) * B.high.den -
            ((z.toNat : ℚ) - ((-z).toNat : ℕ)) * (B.low.den * B.high.den : ℚ) :=
        by ring
      _ = _ := by rw [split_cast, split_cast, num_field]; ring
  · calc
      _ =
          ((B.high.num.toNat : ℚ) - ((-B.high.num).toNat : ℕ)) * B.low.den -
            ((z.toNat : ℚ) - ((-z).toNat : ℕ)) * (B.low.den * B.high.den : ℚ) :=
        by ring
      _ = _ := by rw [split_cast, split_cast, num_field]; ring
private theorem cut_cast (p n : ℕ) : ((p - n : ℕ) : ℚ) = max 0 ((p : ℚ) - n) :=
  by
  rcases le_total p n with h | h
  · rw [Nat.sub_eq_zero_of_le h]; symm; apply max_eq_left;
    exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
private theorem part_value (B : Box) (z : ℤ) (t : ℚ) (hi neg : Bool) :
    let f := inputs B z t;
    let D : ℚ := (B.low.den : ℚ) * B.high.den
    let x : ℚ := (if hi then B.high else B.low) - z
    ((BExpr.eval f (part hi neg) : ℕ) : ℚ) = max 0 (if neg then -x else x) * D :=
  by
  have eq := signed_arm B z t hi
  have hp : 0 ≤ (B.low.den : ℚ) * B.high.den := by positivity
  cases neg
  · simp only [part, Bool.false_eq_true, ite_false, BExpr.eval, cut_cast, eq]
    rw [max_mul_of_nonneg _ _ hp, zero_mul]
  · simp only [part, ite_true, BExpr.eval, cut_cast]
    rw [← neg_sub, eq, ← neg_mul, max_mul_of_nonneg _ _ hp, zero_mul]
private theorem maxsum (x : ℚ) : max 0 x + max 0 (-x) = |x| :=
  by
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
/--
Exact integer distance wiring for both bounds, including intervals crossing the lattice site.
-/
theorem distance_value (B : Box) (z : ℤ) (t : ℚ) (far : Bool) :
    ((BExpr.eval (inputs B z t) (distance far) : ℕ) : ℚ) =
      (if far then (distEnds z B.low B.high).2 else (distEnds z B.low B.high).1) *
        ((B.low.den : ℚ) * B.high.den) :=
  by
  have hp : 0 ≤ (B.low.den : ℚ) * B.high.den := by positivity
  cases far
  · simp only [distance, Bool.false_eq_true, ite_false, BExpr.eval, Nat.cast_max, part_value,
      ite_true, neg_sub, distEnds]
    simp only [← max_mul_of_nonneg _ _ hp]
    congr 1
    exact (sup_sup_sup_comm 0 _ 0 _).trans (by simp)
  · simp only [distance, ite_true, BExpr.eval, Nat.cast_max, Nat.cast_add, part_value,
      Bool.false_eq_true, ite_false, ← add_mul, maxsum, distEnds]
    rw [max_mul_of_nonneg _ _ hp, abs_sub_comm B.low, abs_sub_comm B.high]
/-- Raw fraction fed to the exponential evaluator is exactly the manuscript endpoint. -/
theorem abscissa (B : Box) (z : ℤ) {t : ℚ} (tp : 0 < t) (far : Bool) :
    let f := inputs B z t
    0 < BExpr.eval f denominator ∧
      (BExpr.eval f (numerator far) : ℚ) / (BExpr.eval f denominator : ℚ) =
        (if far then (distEnds z B.low B.high).2 else (distEnds z B.low B.high).1) ^ 2 /
          (2 * t) :=
  by
  have np : 0 < t.num := (Rat.num_pos).mpr tp
  have tn : ((t.num.natAbs : ℕ) : ℚ) = t * t.den := by
    rw [show ((t.num.natAbs : ℕ) : ℚ) = (t.num : ℚ) by
        simpa only [Int.cast_natCast] using
          congrArg (fun i : ℤ => (i : ℚ)) (show (t.num.natAbs : ℤ) = t.num by omega),
      num_field]
  constructor
  · simp only [denominator, BExpr.eval, scale, inputs]
    have h := Int.natAbs_pos.mpr np.ne'; positivity
  · simp only [numerator, denominator, BExpr.eval, scale, inputs, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, distance_value, tn]
    field_simp; ring
end Parameter
end C200.Coding.InnerBits
