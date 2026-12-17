/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GridBracket

/-! # Uniform range-reduced rational evaluator of exp(-x)
For rational input in the active range x < p we use a deterministic bounded variant
of the paired Taylor loop. The same original coefficient recurrence, outward-rounded
integer squares, and grid are used, but small loops are padded for simpler bounds. -/

@[expose] public section

namespace C200.Coding.Resource
/-- Integer grid floor for a nonnegative rational endpoint. -/
def gridLo (s : ℕ) (l : ℚ) := ⌊(s : ℚ) * max 0 l⌋₊
/-- Integer grid ceiling for a rational endpoint, clipped to one. -/
def gridHi (s : ℕ) (u : ℚ) := ⌈(s : ℚ) * min 1 u⌉₊
private theorem initial_grid {s : ℕ} {l u : ℚ} {x : ℝ} (hx : 0 ≤ x) (tx : x ≤ 1)
  (h₁ : (l : ℝ) ≤ x) (h₂ : x ≤ (u : ℝ)) (gap : (u - l) * (s : ℚ) ≤ 1) :
  (gridLo s l : ℝ) ≤ (s : ℝ) * x ∧ (s : ℝ) * x ≤ gridHi s u ∧ gridHi s u ≤ s ∧
  (gridHi s u : ℝ) - (gridLo s l : ℝ) ≤ 3 := by
  have hp : (0 : ℚ) ≤ u := by exact_mod_cast hx.trans h₂
  have f := Nat.floor_le (mul_nonneg (Nat.cast_nonneg s) (le_max_left (0 : ℚ) l))
  have g := Nat.le_ceil ((s : ℚ) * min 1 u)
  have fl := Nat.lt_floor_add_one ((s : ℚ) * max 0 l)
  have cu := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg s) (le_min (by
    norm_num : (0 : ℚ) ≤ 1) hp))
  have f' : (gridLo s l : ℝ) ≤ (s : ℝ) * max 0 (l : ℝ) := by exact_mod_cast f
  have g' : (s : ℝ) * min 1 (u : ℝ) ≤ (gridHi s u : ℝ) := by exact_mod_cast g
  refine ⟨f'.trans (mul_le_mul_of_nonneg_left (max_le hx h₁) (Nat.cast_nonneg s)),
    (mul_le_mul_of_nonneg_left (le_min tx h₂) (Nat.cast_nonneg s)).trans g', ?_, ?_⟩
  · apply Nat.ceil_le.mpr
    simpa using mul_le_mul_of_nonneg_left (min_le_left (1 : ℚ) u) (Nat.cast_nonneg s)
  · have v : (gridHi s u : ℚ) - (gridLo s l : ℚ) ≤ 3 := by
      change (⌈(s : ℚ) * min 1 u⌉₊ : ℚ) - (⌊(s : ℚ) * max 0 l⌋₊ : ℚ) ≤ 3
      have a := mul_le_mul_of_nonneg_left (min_le_right (1 : ℚ) u) (Nat.cast_nonneg s)
      have b := mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) l) (Nat.cast_nonneg s)
      nlinarith
    exact_mod_cast v
/-- Compute a dyadic interval at known reduction depth r for x=2^r*y, 0≤y≤1/2.
The fixed pair count b+1 makes the precision guarantee unconditional. -/
def reducedExp (y : ℚ) (p r : ℕ) : ℚ×ℚ :=
  let b := p + r + 4
  let s := 2 ^ b
  let i := 2 * b + 1
  let a := gridLo s (expPartial y i)
  let c := gridHi s (expPartial y (i + 1))
  ((((squareLow s)^[r] a : ℕ) : ℚ) / s, (((squareUp s)^[r] c : ℕ) : ℚ) / s)
/-- Genuine real-exponential enclosure, with no supplied endpoint accuracy premise. -/
theorem reducedExp_spec {y : ℚ} (hy : 0 ≤ y) (hh : y ≤ 1 / 2) (p r : ℕ) :
    ((reducedExp y p r).1 : ℝ) ≤ Real.exp (-((2 : ℝ) ^ r * y)) ∧
    Real.exp (-((2 : ℝ) ^ r * y)) ≤ ((reducedExp y p r).2 : ℝ) ∧
    (reducedExp y p r).2 - (reducedExp y p r).1 ≤ 1 / (2 : ℚ) ^ p := by
  let b := p + r + 4; let s := 2 ^ b; let i := 2 * b + 1
  let a := gridLo s (expPartial y i); let c := gridHi s (expPartial y (i + 1))
  have ep := actual_paired_exp_enclosure hy hh b
  have scale : (expPartial y (i + 1) - expPartial y i) * (s : ℚ) ≤ 1 := by
    change (expPartial y (2 * b + 2) - expPartial y (2 * b + 1)) * (s : ℚ) ≤ 1
    rw [ep.2.2]
    have small := (expTerm_small hy hh (2 * b + 2)).2
    have sm : (1 / 2 : ℚ) ^ (2 * b + 2) ≤ (1 / 2 : ℚ) ^ b := pow_le_pow_of_le_one (by
      norm_num) (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_right (small.trans sm) (Nat.cast_nonneg s : (0 : ℚ) ≤ s)
    simpa [s, div_pow] using this
  have yn : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have g := initial_grid (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr yn)) ep.1
    ep.2.1 scale
  have sp : 0 < s := by dsimp [s]; positivity
  obtain ⟨l, h, width⟩ := directed_restore sp g.2.2.1 (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr yn)) g.1 g.2.1 r
  have eq : Real.exp (-(y : ℝ)) ^ (2 ^ r) = Real.exp (-((2 : ℝ) ^ r * y)) := by
    rw [←Real.exp_nat_mul]; push_cast; ring_nf
  rw [eq] at l h
  have sp' : (0 : ℝ) < s := by exact_mod_cast sp
  constructor
  · change (((((squareLow s)^[r] a : ℕ) : ℚ) / s : ℚ) : ℝ) ≤ _
    push_cast; exact (div_le_iff₀ sp').mpr (by simpa [mul_comm, a, i] using l)
  constructor
  · change _ ≤ (((((squareUp s)^[r] c : ℕ) : ℚ) / s : ℚ) : ℝ)
    push_cast; exact (le_div_iff₀ sp').mpr (by simpa [mul_comm, c, i] using h)
  · change (((squareUp s)^[r] c : ℕ) : ℚ) / s - (((squareLow s)^[r] a : ℕ) : ℚ) / s ≤ _
    rw [←sub_div, div_le_div_iff₀ (by positivity : (0 : ℚ) < s) (by positivity), one_mul]
    have wid : (((squareUp s)^[r] c : ℕ) : ℝ) - ((squareLow s)^[r] a : ℕ) ≤ (2 : ℝ) ^ r * 5 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right g.2.2.2 2) (by
        positivity : (0 : ℝ) ≤ 2 ^ r)
      linarith
    have out : ((((squareUp s)^[r] c : ℕ) : ℝ) - ((squareLow s)^[r] a : ℕ)) * (2 : ℝ) ^ p ≤ s := by
      have right : (s : ℝ) = (2 : ℝ) ^ r * (2 : ℝ) ^ p * 16 := by
        dsimp [s, b]; push_cast; rw [pow_add, pow_add]; ring
      rw [right]
      calc
        _ ≤ ((2 : ℝ) ^ r * 5) * 2 ^ p := mul_le_mul_of_nonneg_right wid (by positivity)
        _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ 2 ^ r * 2 ^ p by positivity]
    exact_mod_cast out
/-- Certified dyadic evaluator of exp(-x) on any nonnegative rational abscissa.
Large x uses a safe zero-to-2^-p shortcut; remaining inputs use p+1 halvings. -/
def expEnclose (x : ℚ) (p : ℕ) : ℚ×ℚ :=
  if p ≤ x then (0, 1 / (2 : ℚ) ^ p) else reducedExp (x / (2 : ℚ) ^ (p + 1)) p (p + 1)
/-- Both endpoints enclose the actual real exponential, with width at most 2^-p. -/
theorem expEnclose_spec {x : ℚ} (hx : 0 ≤ x) (p : ℕ) :
    ((expEnclose x p).1 : ℝ) ≤ Real.exp (-(x : ℝ)) ∧
    Real.exp (-(x : ℝ)) ≤ ((expEnclose x p).2 : ℝ) ∧
    (expEnclose x p).2 - (expEnclose x p).1 ≤ 1 / (2 : ℚ) ^ p := by
  by_cases hp : (p : ℚ) ≤ x
  · simp only [expEnclose, ite_eq_left hp, Rat.cast_zero, Rat.cast_div, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat, sub_zero, le_refl, and_true]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have ee : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have g : (2 : ℝ) ^ p ≤ Real.exp p := by
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) ee p
    rw [Real.exp_neg, ←one_div]
    exact one_div_le_one_div_of_le (by positivity) (g.trans (Real.exp_le_exp.mpr (by
      exact_mod_cast hp)))
  · have xp : x < (p : ℚ) := lt_of_not_ge hp
    have u : x / (2 : ℚ) ^ (p + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity), pow_succ]
      have pp : (p : ℚ) ≤ (2 : ℚ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
      linarith
    obtain ⟨l, h, d⟩ := reducedExp_spec (div_nonneg hx (by
      positivity : (0 : ℚ) ≤ 2 ^ (p + 1))) u p (p + 1)
    simp only [expEnclose, ite_eq_right hp]
    have eq : ((2 : ℝ) ^ (p + 1)) * ((x / (2 : ℚ) ^ (p + 1) : ℚ) : ℝ) = x := by
      push_cast; field_simp
    exact ⟨eq ▸ l, eq ▸ h, d⟩
end C200.Coding.Resource
