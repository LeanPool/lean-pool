/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/

module

/-!
# Kernel certificates for `CollatzBig.Circuit`

Four comparisons involving integers of up to 630 million bits. The kernel checks outward-rounded
binary bounds on the powers. With

* `a / b = 357638239 / 225644606` (lower convergent of `log₂ 3`),
* `c / d = 630138897 / 397573379` (the next upper convergent),
* `N = 7281311744` (`CollatzBig.Ext.descends_below`),

they state:

* `lowA`:   `2^a / 3^b ≤ 1 - 1/594045519`;
* `upR`:    `2^c / 3^d ≤ 1 + 1/9447912334`;
* `upN`:    `2^c / 3^d ≥ 1 + 1/(2N)`;
* `notDvd`: `2^c - 3^d` does not divide `3^d - 2^d`
  (the quotient would be `≈ 9447912335.13`).

Each interval stores two short endpoints and a common power-of-two scale. Multiplication
rounds the lower endpoint down and the upper endpoint up. The divisibility check uses strict
bounds between successive multiples of the divisor to certify a nonzero remainder.
-/

namespace CollatzBig.CircuitCert

/-- An interval with a common binary scale for its lower and upper endpoints. -/
private structure ScaledBounds where
  lower : Nat
  upper : Nat
  shift : Nat

private def ScaledBounds.Contains (bounds : ScaledBounds) (value : Nat) : Prop :=
  bounds.lower * 2 ^ bounds.shift ≤ value ∧ value ≤ bounds.upper * 2 ^ bounds.shift

private def ScaledBounds.exact (value : Nat) : ScaledBounds := ⟨value, value, 0⟩

private theorem ScaledBounds.exact_contains (value : Nat) : (exact value).Contains value := by
  simp only [Contains, exact, Nat.pow_zero, Nat.mul_one, Nat.le_refl, and_self]

private def ScaledBounds.round (bounds : ScaledBounds) : ScaledBounds :=
  ⟨bounds.lower / 2 ^ 32, bounds.upper / 2 ^ 32 + 1, 32 + bounds.shift⟩

private theorem ScaledBounds.round_contains {bounds : ScaledBounds} {value : Nat}
    (h : bounds.Contains value) : bounds.round.Contains value := by
  simp only [round, Contains, Nat.pow_add]
  constructor
  · rw [← Nat.mul_assoc, Nat.mul_comm (bounds.lower / 2 ^ 32)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) h.1
  · rw [← Nat.mul_assoc, Nat.mul_comm (_ + 1) (2 ^ 32)]
    exact Nat.le_trans h.2
      (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.two_pow_pos 32))))

/-- Remove 32 bits at a time. Five rounds suffice for a product of two 128-bit endpoints. -/
private def ScaledBounds.normalize : Nat → ScaledBounds → ScaledBounds
  | 0, bounds => bounds
  | steps + 1, bounds =>
    if bounds.upper < 2 ^ 128 then bounds else normalize steps bounds.round

private theorem ScaledBounds.normalize_contains (steps : Nat) {bounds : ScaledBounds} {value : Nat}
    (h : bounds.Contains value) : (normalize steps bounds).Contains value := by
  induction steps generalizing bounds with
  | zero => exact h
  | succ _ ih =>
    rw [normalize]
    split
    · exact h
    · exact ih (round_contains h)

private def ScaledBounds.multiply (left right : ScaledBounds) : ScaledBounds :=
  normalize 5 ⟨left.lower * right.lower, left.upper * right.upper, left.shift + right.shift⟩

private theorem ScaledBounds.multiply_contains {left right : ScaledBounds} {a b : Nat}
    (ha : left.Contains a) (hb : right.Contains b) : (left.multiply right).Contains (a * b) := by
  apply normalize_contains
  exact ⟨by simpa only [Nat.pow_add, Nat.mul_mul_mul_comm] using Nat.mul_le_mul ha.1 hb.1,
    by simpa only [Nat.pow_add, Nat.mul_mul_mul_comm] using Nat.mul_le_mul ha.2 hb.2⟩

/-- Binary powering with outward rounding after each multiplication. -/
private def powerBounds (base : Nat) : Nat → Nat → ScaledBounds
  | 0, _ => .exact 1
  | fuel + 1, exponent =>
    let half := powerBounds base fuel (exponent / 2)
    let square := half.multiply half
    if exponent % 2 = 0 then square else square.multiply (.exact base)

private theorem powerBounds_contains (base fuel exponent : Nat) (h : exponent < 2 ^ fuel) :
    (powerBounds base fuel exponent).Contains (base ^ exponent) := by
  induction fuel generalizing exponent with
  | zero =>
    have hz : exponent = 0 := by simpa only [Nat.pow_zero, Nat.lt_one_iff] using h
    subst exponent
    exact ScaledBounds.exact_contains _
  | succ fuel ih =>
    rw [Nat.pow_succ] at h
    have half := ih (exponent / 2) (by omega)
    have square := ScaledBounds.multiply_contains half half
    rw [powerBounds]
    by_cases even : exponent % 2 = 0
    · rw [ite_eq_left even]
      have equal : base ^ (exponent / 2) * base ^ (exponent / 2) = base ^ exponent := by
        rw [← Nat.pow_add, show exponent / 2 + exponent / 2 = exponent by omega]
      exact equal ▸ square
    · rw [ite_eq_right even]
      have equal : base ^ (exponent / 2) * base ^ (exponent / 2) * base = base ^ exponent := by
        rw [← Nat.pow_add, ← Nat.pow_succ,
          show (exponent / 2 + exponent / 2).succ = exponent by omega]
      exact equal ▸ ScaledBounds.multiply_contains square (ScaledBounds.exact_contains base)

private def ScaledBounds.precedes (left right : ScaledBounds) : Bool :=
  if left.shift ≤ right.shift then
    left.upper.blt (right.lower <<< (right.shift - left.shift))
  else
    (left.upper <<< (left.shift - right.shift)).blt right.lower

private theorem ScaledBounds.lt_of_precedes {left right : ScaledBounds} {a b : Nat}
    (ha : left.Contains a) (hb : right.Contains b) (checked : left.precedes right = true) :
    a < b := by
  unfold precedes at checked
  split at checked
  · rename_i shiftOrder
    rw [Nat.blt_eq, Nat.shiftLeft_eq] at checked
    have scaled := Nat.mul_lt_mul_of_pos_right checked (Nat.two_pow_pos left.shift)
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel shiftOrder] at scaled
    exact Nat.lt_of_le_of_lt ha.2 (Nat.lt_of_lt_of_le scaled hb.1)
  · rename_i shiftOrder
    rw [Nat.blt_eq, Nat.shiftLeft_eq] at checked
    have scaled := Nat.mul_lt_mul_of_pos_right checked (Nat.two_pow_pos right.shift)
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_not_ge shiftOrder)] at scaled
    exact Nat.lt_of_le_of_lt ha.2 (Nat.lt_of_lt_of_le scaled hb.1)

private def scaledPowerBounds (coefficient base exponent : Nat) : ScaledBounds :=
  (ScaledBounds.exact coefficient).multiply (powerBounds base 30 exponent)

private def checkScaledPowerLt (leftCoefficient leftBase leftExponent
    rightCoefficient rightBase rightExponent : Nat) : Bool :=
  leftExponent.blt (2 ^ 30) && rightExponent.blt (2 ^ 30) &&
    (scaledPowerBounds leftCoefficient leftBase leftExponent).precedes
      (scaledPowerBounds rightCoefficient rightBase rightExponent)

private theorem scaledPower_lt (leftCoefficient leftBase leftExponent
    rightCoefficient rightBase rightExponent : Nat)
    (checked : checkScaledPowerLt leftCoefficient leftBase leftExponent
      rightCoefficient rightBase rightExponent = true) :
    leftCoefficient * leftBase ^ leftExponent < rightCoefficient * rightBase ^ rightExponent := by
  simp only [checkScaledPowerLt, Bool.and_eq_true, Nat.blt_eq] at checked
  exact ScaledBounds.lt_of_precedes
    (ScaledBounds.multiply_contains (ScaledBounds.exact_contains leftCoefficient)
      (powerBounds_contains leftBase 30 leftExponent checked.1.1))
    (ScaledBounds.multiply_contains (ScaledBounds.exact_contains rightCoefficient)
      (powerBounds_contains rightBase 30 rightExponent checked.1.2))
    checked.2

private theorem checked_split_power_le (blockSize leftCoefficient leftBase leftBlocks leftTail
    rightCoefficient rightBase rightBlocks rightTail : Nat)
    (checked : checkScaledPowerLt leftCoefficient leftBase (blockSize * leftBlocks + leftTail)
      rightCoefficient rightBase (blockSize * rightBlocks + rightTail) = true) :
    leftCoefficient * ((leftBase ^ blockSize) ^ leftBlocks * leftBase ^ leftTail) ≤
      rightCoefficient * ((rightBase ^ blockSize) ^ rightBlocks * rightBase ^ rightTail) := by
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.le_of_lt (scaledPower_lt _ _ _ _ _ _ checked)

private theorem power_le (leftBase leftExponent rightBase rightExponent : Nat)
    (checked : checkScaledPowerLt 1 leftBase leftExponent 1 rightBase rightExponent = true) :
    leftBase ^ leftExponent ≤ rightBase ^ rightExponent := by
  simpa only [Nat.one_mul] using Nat.le_of_lt
    (scaledPower_lt 1 leftBase leftExponent 1 rightBase rightExponent checked)

private theorem mod_ne_zero_of_between_multiples {dividend divisor quotient : Nat}
    (lower : quotient * divisor < dividend) (upper : dividend < (quotient + 1) * divisor) :
    dividend % divisor ≠ 0 := by
  intro remainder
  have division := Nat.div_eq_of_lt_le (Nat.le_of_lt lower) upper
  have decomposition := Nat.mod_add_div dividend divisor
  rw [remainder, Nat.zero_add, division, Nat.mul_comm divisor] at decomposition
  exact (Nat.ne_of_lt lower) decomposition

private theorem quotient_lower_bound {a b c scale quotient : Nat}
    (order : a ≤ b) (positive : 0 < scale) (small : scale * c ≤ b)
    (checked : (quotient * scale + 1) * b < ((quotient + 1) * scale) * a) :
    quotient * (b - a) < a - c := by
  have within : scale * (quotient * b + c) ≤ (quotient * scale + 1) * b := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm scale quotient, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left small _
  have h := Nat.lt_of_le_of_lt within checked
  rw [Nat.mul_comm (quotient + 1) scale, Nat.mul_assoc] at h
  have reduced := (Nat.mul_lt_mul_left positive).mp h
  rw [Nat.add_mul, Nat.one_mul] at reduced
  have scaledOrder := Nat.mul_le_mul_left quotient order
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem quotient_upper_bound {a b c factor : Nat}
    (checked : (factor + 1) * a < factor * b) : a - c < factor * (b - a) := by
  rw [Nat.add_mul, Nat.one_mul] at checked
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem checked_split_power_mod_ne_zero (blockSize smallBlocks smallTail
    largeBlocks largeTail quotient scaleExponent : Nat)
    (gap : blockSize * smallBlocks + smallTail + scaleExponent ≤ blockSize * largeBlocks + largeTail)
    (ordered : checkScaledPowerLt 1 3 (blockSize * smallBlocks + smallTail)
      1 2 (blockSize * largeBlocks + largeTail) = true)
    (lower : checkScaledPowerLt (quotient * 2 ^ scaleExponent + 1) 2
      (blockSize * largeBlocks + largeTail) ((quotient + 1) * 2 ^ scaleExponent) 3
      (blockSize * smallBlocks + smallTail) = true)
    (upper : checkScaledPowerLt (quotient + 1 + 1) 3 (blockSize * smallBlocks + smallTail)
      (quotient + 1) 2 (blockSize * largeBlocks + largeTail) = true) :
    ((3 ^ blockSize) ^ smallBlocks * 3 ^ smallTail - (2 ^ blockSize) ^ smallBlocks * 2 ^ smallTail) %
      ((2 ^ blockSize) ^ largeBlocks * 2 ^ largeTail - (3 ^ blockSize) ^ smallBlocks * 3 ^ smallTail)
      ≠ 0 := by
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  apply mod_ne_zero_of_between_multiples (quotient := quotient)
  · apply quotient_lower_bound (scale := 2 ^ scaleExponent)
    · exact power_le _ _ _ _ ordered
    · exact Nat.two_pow_pos _
    · rw [Nat.mul_comm, ← Nat.pow_add]
      exact Nat.pow_le_pow_right Nat.zero_lt_two gap
    · exact scaledPower_lt _ _ _ _ _ _ lower
  · exact quotient_upper_bound (scaledPower_lt _ _ _ _ _ _ upper)

private theorem lowACheck :
    checkScaledPowerLt 594045519 2 (1048576 * 341 + 73823)
      (594045519 - 1) 3 (1048576 * 215 + 200766) = true := by decide +kernel

private theorem upRCheck :
    checkScaledPowerLt 9447912334 2 (1048576 * 600 + 993297)
      (9447912334 + 1) 3 (1048576 * 379 + 163075) = true := by decide +kernel

private theorem upNCheck :
    checkScaledPowerLt (2 * 7281311744 + 1) 3 (1048576 * 379 + 163075)
      (2 * 7281311744) 2 (1048576 * 600 + 993297) = true := by decide +kernel

private theorem notDvdChecks :
    checkScaledPowerLt 1 3 (1048576 * 379 + 163075) 1 2 (1048576 * 600 + 993297) = true ∧
    checkScaledPowerLt (9447912335 * 2 ^ 40 + 1) 2 (1048576 * 600 + 993297)
      ((9447912335 + 1) * 2 ^ 40) 3 (1048576 * 379 + 163075) = true ∧
    checkScaledPowerLt (9447912335 + 1 + 1) 3 (1048576 * 379 + 163075)
      (9447912335 + 1) 2 (1048576 * 600 + 993297) = true := by decide +kernel

end CollatzBig.CircuitCert

public section

namespace CollatzBig.CircuitCert

/-! Each statement is universally quantified over a function `p` equal to `^`, so that it can be
transported to Mathlib's `Monoid.npow` instance (`CollatzBig.Circuit`) by a defeq check under the
binder `p`: a kernel defeq check between two different closed forms of these numbers would try to
evaluate `3 ^ 397573379` in one step and fail.

Each proof keeps the original split power form in its auxiliary theorem. Elaborating the
comparison witness before matching the goal avoids normalizing the closed powers. -/

/-- `594045519 * 2^357638239 ≤ 594045518 * 3^225644606`. -/
theorem lowA (p : Nat → Nat → Nat) (hp : ∀ a b, p a b = a ^ b) :
    594045519 * p 2 (1048576 * 341 + 73823)
    ≤ (594045519 - 1) * p 3 (1048576 * 215 + 200766) := by
  rw [hp, hp]
  rw [Nat.pow_add 2 (1048576 * 341) 73823, Nat.pow_mul 2 1048576 341,
    Nat.pow_add 3 (1048576 * 215) 200766, Nat.pow_mul 3 1048576 215]
  as_aux_lemma =>
    have bound := checked_split_power_le 1048576 594045519 2 341 73823
      (594045519 - 1) 3 215 200766 lowACheck
    exact bound

/-- `9447912334 * 2^630138897 ≤ 9447912335 * 3^397573379`. -/
theorem upR (p : Nat → Nat → Nat) (hp : ∀ a b, p a b = a ^ b) :
    9447912334 * p 2 (1048576 * 600 + 993297)
    ≤ (9447912334 + 1) * p 3 (1048576 * 379 + 163075) := by
  rw [hp, hp]
  rw [Nat.pow_add 2 (1048576 * 600) 993297, Nat.pow_mul 2 1048576 600,
    Nat.pow_add 3 (1048576 * 379) 163075, Nat.pow_mul 3 1048576 379]
  as_aux_lemma =>
    have bound := checked_split_power_le 1048576 9447912334 2 600 993297
      (9447912334 + 1) 3 379 163075 upRCheck
    exact bound

/-- `(2N + 1) * 3^397573379 ≤ 2N * 2^630138897` with `N = 7281311744`. -/
theorem upN (p : Nat → Nat → Nat) (hp : ∀ a b, p a b = a ^ b) :
    (2 * 7281311744 + 1) * p 3 (1048576 * 379 + 163075)
    ≤ 2 * 7281311744 * p 2 (1048576 * 600 + 993297) := by
  rw [hp, hp]
  rw [Nat.pow_add 3 (1048576 * 379) 163075, Nat.pow_mul 3 1048576 379,
    Nat.pow_add 2 (1048576 * 600) 993297, Nat.pow_mul 2 1048576 600]
  as_aux_lemma =>
    have bound := checked_split_power_le 1048576 (2 * 7281311744 + 1) 3 379 163075
      (2 * 7281311744) 2 600 993297 upNCheck
    exact bound

/-- `(3^397573379 - 2^397573379) % (2^630138897 - 3^397573379) ≠ 0`. -/
theorem notDvd (p : Nat → Nat → Nat) (hp : ∀ a b, p a b = a ^ b) :
    (p 3 (1048576 * 379 + 163075) - p 2 (1048576 * 379 + 163075))
    % (p 2 (1048576 * 600 + 993297) - p 3 (1048576 * 379 + 163075)) ≠ 0 := by
  rw [hp, hp, hp]
  rw [Nat.pow_add 3 (1048576 * 379) 163075, Nat.pow_mul 3 1048576 379,
    Nat.pow_add 2 (1048576 * 379) 163075, Nat.pow_mul 2 1048576 379,
    Nat.pow_add 2 (1048576 * 600) 993297, Nat.pow_mul 2 1048576 600]
  as_aux_lemma =>
    exact checked_split_power_mod_ne_zero 1048576 379 163075 600 993297 9447912335 40
      (by decide) notDvdChecks.1 notDvdChecks.2.1 notDvdChecks.2.2

end CollatzBig.CircuitCert
