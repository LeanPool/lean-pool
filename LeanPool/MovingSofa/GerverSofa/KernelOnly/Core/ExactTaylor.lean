/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MovingSofa.GerverSofa.KernelOnly.Core.Bundle001

/-!
# Exact Taylor sums over a common denominator

The denominator of each new term contains that of the previous sum. Keeping
only the scaled numerator makes decimal rounding an integer division.
-/

@[expose] public section

namespace GerverSofa.ExactReplay

/-- The common denominator after including term `index`. -/
def taylorDenominator (argument : ℚ) (offset index : ℕ) : ℕ :=
  let power := 2 * index + offset
  argument.den ^ power * power.factorial

/-- The factor by which the denominator grows on appending a term. -/
def taylorFactor (argument : ℚ) (offset index : ℕ) : ℕ :=
  let power := 2 * index + offset
  argument.den ^ 2 * (power + 1) * (power + 2)

/-- The signed numerator of one Taylor term at the common denominator. -/
def taylorTermNumerator (argument : ℚ) (offset index : ℕ) : ℤ :=
  let power := argument.num ^ (2 * index + offset)
  if index % 2 = 0 then power else -power

/-- Exact numerator of the sum through the selected index. -/
def taylorNumerator (argument : ℚ) (offset : ℕ) : ℕ → ℤ
  | 0 => taylorTermNumerator argument offset 0
  | index + 1 =>
    taylorNumerator argument offset index * (taylorFactor argument offset index : ℤ) +
      taylorTermNumerator argument offset (index + 1)

private theorem taylorDenominator_succ (argument : ℚ) (offset index : ℕ) :
    taylorDenominator argument offset (index + 1) =
      taylorDenominator argument offset index * taylorFactor argument offset index := by
  have exponent : 2 * (index + 1) + offset = 2 * index + offset + 1 + 1 := by omega
  dsimp only [taylorDenominator, taylorFactor]
  rw [exponent, pow_succ, pow_succ, Nat.factorial_succ, Nat.factorial_succ, pow_two]
  ring

private theorem taylorTerm_eq (argument : ℚ) (offset index : ℕ) :
    q (taylorTermNumerator argument offset index) (taylorDenominator argument offset index) =
      signedTerm index argument (2 * index + offset) := by
  have fraction : (argument.num : ℚ) / (argument.den : ℚ) = argument := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.num_divInt_den argument
  have power : (argument.num : ℚ) ^ (2 * index + offset) /
      (argument.den : ℚ) ^ (2 * index + offset) = argument ^ (2 * index + offset) := by
    rw [← div_pow, fraction]
  simp only [q, taylorTermNumerator, taylorDenominator, signedTerm, factorialQ, Nat.cast_mul,
    Nat.cast_pow]
  split_ifs
  · rw [Int.cast_pow, ← div_div, power]
  · rw [Int.cast_neg, Int.cast_pow, neg_div, ← div_div, power]

private theorem q_add_scaled (a b : ℤ) {d f : ℕ} (positiveD : 0 < d) (positiveF : 0 < f) :
    q (a * (f : ℤ) + b) (d * f) = q a d + q b (d * f) := by
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast positiveD.ne'
  have hf : (f : ℚ) ≠ 0 := by exact_mod_cast positiveF.ne'
  simp only [q, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [hd, hf]

private theorem taylorSum_eq (argument : ℚ) (offset index : ℕ) :
    q (taylorNumerator argument offset index) (taylorDenominator argument offset index) =
      ∑ k ∈ Finset.range (index + 1), signedTerm k argument (2 * k + offset) := by
  induction index with
  | zero =>
    change q (taylorTermNumerator argument offset 0) (taylorDenominator argument offset 0) =
      ∑ k ∈ Finset.range 1, signedTerm k argument (2 * k + offset)
    rw [Finset.sum_range_one]
    exact taylorTerm_eq argument offset 0
  | succ index inductionHypothesis =>
    rw [Finset.sum_range_succ, ← inductionHypothesis, ← taylorTerm_eq argument offset (index + 1)]
    rw [taylorNumerator, taylorDenominator_succ]
    exact q_add_scaled _ _ (Nat.mul_pos (pow_pos argument.den_pos _) (Nat.factorial_pos _))
      (Nat.mul_pos (Nat.mul_pos (pow_pos argument.den_pos _) (Nat.succ_pos _))
        (by omega))

private theorem q_mul_decimal (num : ℤ) (den : ℕ) :
    q num den * (10 : ℚ) ^ 60 = ((num * ((10 : ℕ) ^ 60 : ℤ) : ℤ) : ℚ) / (den : ℚ) := by
  simp only [q, Int.cast_mul, Nat.cast_ofNat]
  ring

/-- Round an unreduced fraction down on the 60-decimal grid. -/
def lowerDecimal (num : ℤ) (den : ℕ) : ℚ :=
  let grid : ℕ := 10 ^ 60
  q ((num * (grid : ℤ)) / (den : ℤ)) grid

/-- Round an unreduced fraction up on the 60-decimal grid. -/
def upperDecimal (num : ℤ) (den : ℕ) : ℚ :=
  let grid : ℕ := 10 ^ 60
  q (-((-(num * (grid : ℤ))) / (den : ℤ))) grid

private theorem lowerDecimal_eq (num : ℤ) (den : ℕ) :
    lowerDecimal num den = floorDecimal (q num den) := by
  unfold lowerDecimal floorDecimal q
  change _ = (⌊q num den * (10 : ℚ) ^ 60⌋ : ℚ) / (10 : ℚ) ^ 60
  rw [q_mul_decimal, Rat.floor_intCast_div_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem upperDecimal_eq (num : ℤ) (den : ℕ) :
    upperDecimal num den = ceilDecimal (q num den) := by
  unfold upperDecimal ceilDecimal q
  change _ = (⌈q num den * (10 : ℚ) ^ 60⌉ : ℚ) / (10 : ℚ) ^ 60
  rw [q_mul_decimal, Rat.ceil_intCast_div_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem taylor_twenty_le_nineteen (argument : ℚ) (offset : ℕ) (nonnegative : 0 ≤ argument) :
    (∑ k ∈ Finset.range 20, signedTerm k argument (2 * k + offset)) ≤
      ∑ k ∈ Finset.range 19, signedTerm k argument (2 * k + offset) := by
  rw [show (20 : ℕ) = 19 + 1 from rfl, Finset.sum_range_succ]
  apply add_le_of_nonpos_right
  unfold signedTerm
  have odd : (19 : ℕ) % 2 ≠ 0 := by decide
  rw [ite_eq_right odd]
  exact neg_nonpos.mpr (div_nonneg (pow_nonneg nonnegative _) (Nat.cast_nonneg _))

/-- Round with the twentieth Taylor term on lower bounds and the nineteenth on upper bounds. -/
def roundTaylorInterval (offset : ℕ) (low high : ℚ) (fallback : RatInterval) :
    RatInterval :=
  if 0 ≤ low ∧ 0 ≤ high then
    ⟨lowerDecimal (taylorNumerator low offset 19) (taylorDenominator low offset 19),
      upperDecimal (taylorNumerator high offset 18) (taylorDenominator high offset 18)⟩
  else fallback

/-- Sine enclosure with unreduced Taylor numerators before decimal rounding. -/
def sinSmallExact (input : RatInterval) : RatInterval :=
  roundTaylorInterval 1 input.lo input.hi (sinSmall input)

/-- Cosine enclosure with unreduced Taylor numerators before decimal rounding. -/
def cosSmallExact (input : RatInterval) : RatInterval :=
  roundTaylorInterval 0 input.hi input.lo (cosSmall input)

private theorem sinSmallExact_eq (input : RatInterval) : sinSmallExact input = sinSmall input := by
  unfold sinSmallExact roundTaylorInterval
  split_ifs with nonnegative
  · have lower : sinPartial input.lo 20 ≤ sinPartial input.lo 19 :=
      taylor_twenty_le_nineteen input.lo 1 nonnegative.1
    have upper : sinPartial input.hi 20 ≤ sinPartial input.hi 19 :=
      taylor_twenty_le_nineteen input.hi 1 nonnegative.2
    simp only [sinSmall, outwardDecimal, sinBound, min_eq_right lower, max_eq_left upper]
    rw [lowerDecimal_eq, upperDecimal_eq, taylorSum_eq, taylorSum_eq]
    rfl
  · rfl

private theorem cosSmallExact_eq (input : RatInterval) : cosSmallExact input = cosSmall input := by
  unfold cosSmallExact roundTaylorInterval
  split_ifs with nonnegative
  · have lower : cosPartial input.hi 20 ≤ cosPartial input.hi 19 := by
      simpa only [cosPartial, add_zero] using taylor_twenty_le_nineteen input.hi 0 nonnegative.1
    have upper : cosPartial input.lo 20 ≤ cosPartial input.lo 19 := by
      simpa only [cosPartial, add_zero] using taylor_twenty_le_nineteen input.lo 0 nonnegative.2
    simp only [cosSmall, outwardDecimal, cosBound, min_eq_right lower, max_eq_left upper]
    rw [lowerDecimal_eq, upperDecimal_eq, taylorSum_eq, taylorSum_eq]
    simp only [cosPartial, add_zero]
  · rfl

/-- Exact sine interval for the mesh certificate. -/
def sineIntervalExact (input : RatInterval) : RatInterval :=
  let clamped := physicalClamp input
  if clamped.hi ≤ 9 / 10 then sinSmallExact clamped
  else
    let complement := complementInterval clamped
    if complement.hi ≤ 9 / 10 then cosSmallExact complement else universalTrigInterval

/-- Exact cosine interval for the mesh certificate. -/
def cosineIntervalExact (input : RatInterval) : RatInterval :=
  let clamped := physicalClamp input
  if clamped.hi ≤ 9 / 10 then cosSmallExact clamped
  else
    let complement := complementInterval clamped
    if complement.hi ≤ 9 / 10 then sinSmallExact complement else universalTrigInterval

/-- The exact sine calculation gives the original interval. -/
theorem sineIntervalExact_eq (input : RatInterval) :
    sineIntervalExact input = sineInterval input := by
  simp only [sineIntervalExact, sineInterval, sinI, sinSmallExact_eq, cosSmallExact_eq]

/-- The exact cosine calculation gives the original interval. -/
theorem cosineIntervalExact_eq (input : RatInterval) :
    cosineIntervalExact input = cosineInterval input := by
  simp only [cosineIntervalExact, cosineInterval, cosI, sinSmallExact_eq, cosSmallExact_eq]

end GerverSofa.ExactReplay
