/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BinaryNative
public import LeanPool.ConservedThermalRegister.C200Schedule

/-! # Outer word work is polynomial in the original specimen depth
The coefficients and exponents can depend on the fixed design parameters. The operation count
is not polynomial in the bit length of d; the manuscript's complexity statement is in d. -/

@[expose] public section

namespace C200.Coding.Resource.Binary
/-- Original-depth upper bound for the word-alphabet size at the integer-log block schedule. -/
theorem alphabet_bound_geom {w M d : ℕ} (h : w ≤ geom M d) :
    2^w≤(2*(d+1))^M := by
  have p : 2^bitWindow d≤2*(d+1) := by
    unfold bitWindow
    rw [Nat.log2_eq_log_two,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero d))
  calc
    2^w≤2^geom M d := Nat.pow_le_pow_right (by decide) h
    _=(2^bitWindow d)^M := pow_mul _ _ _
    _≤_ := Nat.pow_le_pow_left p _
/-- One explicit polynomial envelope for the finite-field construction plus outer decode. -/
def nativeOuterBudget (M d : ℕ) : ℕ :=
  let Q := (2 * (d + 1)) ^ M
  let B := Q * (10 * Q * Q + Q + 1)
  let E := d * (d + 4 * d + 1) + 2 * (d + 1) * (d + d + d) * (d + d + d + 1) + 2 * d * d
  Q * (Q * (Q + 1 + B + 1) + 1 + 1) + E * (Q + 1 + B + 10 * Q * Q + Q + 1)
/-- On the same input and the same returned answer, this bound depends on d and fixed M
alone; no empirical time samples or hidden word-size/field-order factors. -/
theorem outer_native_depth {w n M d m z : ℕ} (pos : 0 < w) (width : w ≤ geom M d) (hd : n ≤ d)
    (radius : m + 2 * z ≤ n) (a y : Fin n → Word w) :
    (binaryDecode pos m z a y).2 ≤ nativeOuterBudget M d :=
  by
  let Q := (2 * (d + 1)) ^ M
  have qq : 2 ^ w ≤ Q := alphabet_bound_geom width
  have ww : w ≤ Q := (Nat.lt_two_pow_self (n := w)).le.trans qq
  have mm : m ≤ d := by omega
  have zz : z ≤ d := by omega
  refine ((binaryDecode_spec pos m z a y).2).trans ?_
  change
    2 ^ w * (2 ^ w * (w + 1 + (2 ^ w * (10 * w * w + w + 1)) + 1) + 1 + 1) +
        _ * (w + 1 + (2 ^ w * (10 * w * w + w + 1)) + 10 * w * w + w + 1) ≤
      _
  dsimp only [nativeOuterBudget]
  gcongr
/-- The actual paper's width is the floor of the inner rate times the logarithmic block
length. In the allowed 0≤ri≤1 range this supplies the preceding width premise. -/
theorem scheduled_outer_depth {d M m z : ℕ} {ri : ℝ} (rate : ri ≤ 1)
    (pos : 0 < ⌊ri * geom M d⌋₊) (rad : m + 2 * z ≤ d / geom M d)
    (a y : Fin (d / geom M d) → Word ⌊ri * geom M d⌋₊) :
    (binaryDecode pos m z a y).2 ≤ nativeOuterBudget M d :=
  by
  apply outer_native_depth pos _ (Nat.div_le_self ..) rad
  have h : ri * (geom M d : ℝ) ≤ (geom M d : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (geom M d))
  simpa using Nat.floor_mono h
end C200.Coding.Resource.Binary
