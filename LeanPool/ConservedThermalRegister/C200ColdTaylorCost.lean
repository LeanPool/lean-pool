/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdTaylorMachine

/-! # Cold exponent: exact raw integer evaluator and polynomial register limits
An input rational is named by numerator and denominator. The second denominator is
only shifted left for range reduction. No reduced denominator or root finding is required
inside the Taylor loop. -/

@[expose] public section

namespace C200.Coding.Resource
/-- Each retained integer fits the stated bit exponent even *before* reduction.
The terms and sums are stored with denominators B^j j!, not a stack of reduced fractions. -/
theorem taylorRegs_size (A B j H K : ℕ) (bp : 0 < B) (small : 2 * A ≤ B)
    (input : B ≤ 2 ^ H) (index : j ≤ 2 ^ K) :
    let x := taylorRegs A B j; let W := j * (H + K) + (K + 1)
    x.t ≤ 2 ^ W ∧ x.d ≤ 2 ^ W ∧ x.s.natAbs ≤ 2 ^ W := by
  let x := taylorRegs A B j
  have Bp : (0 : ℚ) < B := by exact_mod_cast bp
  have q0 : 0 ≤ (A : ℚ) / B := by positivity
  have q1 : (A : ℚ) / B ≤ 1 / 2 := by
    apply (div_le_iff₀ Bp).mpr
    have sm : (2 : ℚ) * A ≤ B := by exact_mod_cast small
    linarith
  have D : x.d ≤ 2 ^ (j * (H + K)) := by
    rw [(taylorRegs_magnitudes ..).2]
    calc
      _ ≤ (2 ^ H) ^ j * (2 ^ K) ^ j := Nat.mul_le_mul (Nat.pow_le_pow_left input _)
        ((Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left index _))
      _ = _ := by rw [←mul_pow, ←pow_add, ←pow_mul, Nat.mul_comm]
  obtain ⟨dp, _, term, partialSum⟩ := taylorRegs_eq A B j bp
  have DD : (0 : ℚ) < x.d := by exact_mod_cast dp
  have tm : (x.t : ℚ) / x.d ≤ 1 := by
    rw [term]; exact (expTerm_small q0 q1 _).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have t : x.t ≤ x.d := by exact_mod_cast (show (x.t : ℚ) ≤ x.d by
    simpa using (div_le_iff₀ DD).mp tm)
  have s : |((x.s : ℤ) : ℚ) / x.d| ≤ (j : ℚ) + 1 := by
    rw [partialSum]; exact expPartial_abs_le q0 q1 _
  rw [abs_div, abs_of_nonneg DD.le, div_le_iff₀ DD] at s
  have ss : x.s.natAbs ≤ (j + 1) * x.d := by
    exact_mod_cast (show (x.s.natAbs : ℤ) ≤ ((j + 1) * x.d : ℕ) by
      rw [Int.natCast_natAbs]; exact_mod_cast s)
  have step : j + 1 ≤ 2 ^ (K + 1) := by
    rw [pow_succ]
    have : (0 : ℕ) < 2 ^ K := by positivity
    omega
  have D' : 2 ^ (j * (H + K)) ≤ 2 ^ (j * (H + K) + (K + 1)) := Nat.pow_le_pow_right (by
    decide) (by omega)
  refine ⟨t.trans (D.trans D'), D.trans D', ?_⟩
  calc
    _ ≤ (j + 1) * x.d := ss
    _ ≤ 2 ^ (K + 1) * 2 ^ (j * (H + K)) := Nat.mul_le_mul step D
    _ = _ := by rw [Nat.mul_comm, ←pow_add]
/-- Raw implementation of the executable dyadic evaluator at rational x, using one
padded stream of integer records. -/
def rawExp (x : ℚ) (p : ℕ) : ℚ×ℚ :=
  if p ≤ x then (0, 1 / (2 : ℚ) ^ p) else rawReduced x.num.natAbs (x.den * 2 ^ (p + 1)) p (p + 1)
/-- The raw integer machine gives literally the same cold endpoint rows as before. -/
theorem rawExp_eq {x : ℚ} (hx : 0 ≤ x) (p : ℕ) : rawExp x p = expEnclose x p := by
  unfold rawExp expEnclose
  split
  · rfl
  · rw [rawReduced_eq _ _ _ _ (Nat.mul_pos x.den_pos (by positivity))]
    congr 1
    have nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
    have hrat : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
      have h : ((x.num.natAbs : ℕ) : ℤ) = x.num := (Int.natCast_natAbs _).trans (abs_of_nonneg nn)
      simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℚ)) h
    rw [hrat]; push_cast
    rw [←div_div, x.num_div_den]
/-- For the literal call made by rawExp, every Taylor iteration has a linear operation
count and a polynomial register envelope in the requested precision and the original
input denominator bit budget H. Not a machine model for reading T or the offset. -/
theorem rawExp_work {x : ℚ} (hx : 0 ≤ x) {p H : ℕ} (active : x < (p : ℚ)) (inp : x.den ≤ 2 ^ H)
    {j : ℕ} (hj : j ≤ 2 * (p + (p + 1) + 4) + 2) :
    let A := x.num.natAbs; let B := x.den * 2 ^ (p + 1); let S := 2 * (p + (p + 1) + 4) + 2
    let W := S * (H + (p + 1) + S) + (S + 1)
    let v := taylorRegs A B j
    v.ops = 8 * j ∧ v.t ≤ 2 ^ W ∧ v.d ≤ 2 ^ W ∧ v.s.natAbs ≤ 2 ^ W := by
  let A := x.num.natAbs; let B := x.den * 2 ^ (p + 1); let S := 2 * (p + (p + 1) + 4) + 2
  have hp : 0 < B := Nat.mul_pos x.den_pos (by positivity)
  have xr : x.num.natAbs ≤ p * x.den := rat_num_bound (by rw [abs_of_nonneg hx]; exact active.le)
  have sm : 2 * A ≤ B := by
    calc
      _ ≤ 2 * (p * x.den) := Nat.mul_le_mul_left _ xr
      _ ≤ x.den * 2 ^ (p + 1) := by
        rw [pow_succ]; nlinarith [Nat.mul_le_mul_right x.den (Nat.lt_two_pow_self (n := p)).le]
  have inp' : B ≤ 2 ^ (H + (p + 1)) := by rw [pow_add]; exact Nat.mul_le_mul_right _ inp
  have ind : j ≤ 2 ^ S := hj.trans (Nat.lt_two_pow_self (n := S)).le
  obtain ⟨a, d, s⟩ := taylorRegs_size A B j (H + (p + 1)) S hp sm inp' ind
  have high : 2 ^ (j * (H + (p + 1) + S) + (S + 1)) ≤ 2 ^ (S * (H + (p + 1) + S) + (S + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _)
  exact ⟨(taylorRegs_eq A B j hp).2.1, a.trans high, d.trans high, s.trans high⟩
end C200.Coding.Resource
