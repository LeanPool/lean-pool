/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdTaylorCost
public import LeanPool.ConservedThermalRegister.C200ColdNative

/-! # Entire cold Gaussian table shares one integer denominator
Both directed endpoints, the partition including its tail, and all rounding decisions
are implemented by bounded whole numbers, not by an accumulating fraction oracle. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset
/-- Common finer denominator for every wide or active exponential bracket at p bits. -/
def gridSize (p : ℕ) : ℕ :=
  2 ^ (p + (p + 1) + 4)
/-- Ticks on the common grid corresponding to a size 2^(-p) upper tail. -/
def shortTicks (p : ℕ) : ℕ :=
  2 ^ ((p + 1) + 4)
theorem scale_split (p : ℕ) : gridSize p = 2 ^ p * shortTicks p := by
  simp [gridSize, shortTicks, pow_add, Nat.mul_assoc]
/-- Reuse the actual integer numerator/denominator stream directly in the shared grid. -/
def rawFixed (x : ℚ) (p : ℕ) : ℕ × ℕ :=
  if p ≤ x then (0, shortTicks p)
  else
    let i := 2 * (p + (p + 1) + 4) + 1
    let B := x.den * 2 ^ (p + 1)
    let l := taylorRegs x.num.natAbs B i;
    let h := l.next x.num.natAbs B i
    let s := gridSize p
    ((squareLow s)^[p + 1] (gridLo s ((l.s : ℚ) / l.d)),
      (squareUp s)^[p + 1] (gridHi s ((h.s : ℚ) / h.d)))
/-- The two integers on the fixed denominator equal the exact previously audited outputs. -/
theorem fixed_decodes {x : ℚ} (hn : 0 ≤ x) (p : ℕ) :
    (((rawFixed x p).1 : ℚ) / gridSize p, ((rawFixed x p).2 : ℚ) / gridSize p) =
      expEnclose x p :=
  by
  rw [← rawExp_eq hn]
  unfold rawExp rawFixed
  split
  · rw [scale_split]; push_cast
    apply Prod.ext <;> dsimp <;> field_simp [shortTicks]; simp
  · rfl
/-- Both numerator endpoints individually lie on [0,S], including the upper clipped
endpoint after its last rounded square. -/
theorem fixed_bounded {x : ℚ} (hx : 0 ≤ x) (p : ℕ) :
    (rawFixed x p).1 ≤ gridSize p ∧ (rawFixed x p).2 ≤ gridSize p :=
  by
  have s0 : (0 : ℝ) < gridSize p := by dsimp [gridSize]; positivity
  have lo := congrArg Prod.fst (fixed_decodes hx p)
  have yes :=
    (expEnclose_spec hx p).1.trans
      (Real.exp_le_one_iff.mpr (by exact_mod_cast neg_nonpos.mpr hx))
  change ((rawFixed x p).1 : ℚ) / gridSize p = (expEnclose x p).1 at lo
  rw [← lo] at yes; push_cast at yes
  constructor
  · exact_mod_cast
      (show ((rawFixed x p).1 : ℝ) ≤ gridSize p by simpa using (div_le_iff₀ s0).mp yes)
  · unfold rawFixed
    split
    · change shortTicks p ≤ gridSize p
      rw [scale_split]; exact Nat.le_mul_of_pos_left _ (by positivity)
    · let s := gridSize p
      change (squareUp s)^[p + 1] (gridHi s _) ≤ s
      generalize (↑(_) : ℚ) / ((_) : ℚ) = z
      have ceil (z : ℚ) : gridHi s z ≤ s :=
        Nat.ceil_le.mpr <| by
          simpa using mul_le_mul_of_nonneg_left (min_le_left (1 : ℚ) z) (Nat.cast_nonneg s)
      exact (iter_square_fixed_storage (Nat.zero_le s) (ceil _) (p + 1)).2
/--
Actual fixed-grid lower and upper thermal coefficients from the two addressed exponent calls.
-/
def fixedCell (B : Box) (b : ℕ) (i : Sites b) : ℕ × ℕ :=
  let d := distEnds (site i) B.low B.high
  ((rawFixed (d.2 ^ 2 / (2 * B.cold)) b).1, (rawFixed (d.1 ^ 2 / (2 * B.hot)) b).2)
theorem fixedCell_decode {B : Box} (z : 0 < B.cold) (zz : 0 < B.hot) (b : ℕ) (i : Sites b) :
    let v := fixedCell B b i
    ((v.1 : ℚ) / gridSize b, (v.2 : ℚ) / gridSize b) = nativeCell B b b i :=
  by
  let d := distEnds (site i) B.low B.high
  let l := d.2 ^ 2 / (2 * B.cold); let h := d.1 ^ 2 / (2 * B.hot)
  have lh : 0 ≤ l := div_nonneg (sq_nonneg _) (by positivity)
  have hh : 0 ≤ h := div_nonneg (sq_nonneg _) (by positivity)
  change
    (((rawFixed l b).1 : ℚ) / gridSize b, ((rawFixed h b).2 : ℚ) / gridSize b) =
      ((expEnclose l b).1, (expEnclose h b).2)
  have leq := congrArg Prod.fst (fixed_decodes lh b)
  have heq := congrArg Prod.snd (fixed_decodes hh b)
  exact Prod.ext leq heq
/-- Both coefficients fit in the same 2b+5-bit exponent even when T is small. -/
theorem fixedCell_size {B : Box} (z : 0 < B.cold) (zz : 0 < B.hot) (b : ℕ) (i : Sites b) :
    (fixedCell B b i).1 ≤ gridSize b ∧ (fixedCell B b i).2 ≤ gridSize b :=
  by
  let d := distEnds (site i) B.low B.high
  let l := d.2 ^ 2 / (2 * B.cold); let h := d.1 ^ 2 / (2 * B.hot)
  have lh : 0 ≤ l := div_nonneg (sq_nonneg _) (by positivity)
  have hh : 0 ≤ h := div_nonneg (sq_nonneg _) (by positivity)
  exact ⟨(fixed_bounded lh b).1, (fixed_bounded hh b).2⟩
end C200.Coding.Resource
