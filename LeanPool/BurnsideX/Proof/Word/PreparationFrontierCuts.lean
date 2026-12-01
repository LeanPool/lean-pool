/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-! # A short output suffix stays strictly inside the original seam frontier -/

@[expose] public section

namespace BurnsideX.Proof

/-- The same crossing occurrence and the two separate input/middle budgets
leave more than 30 periods on its right. No word operation or preparation
construction is implemented or assumed by this numerical deduction. -/
theorem preparation_right_overlap_length_gt
    (n d total left middle right : ℕ) (κ : ℚ)
    (hn : 396 ≤ n) (hκ : κ ≤ (n : ℚ) / 2 + 89)
    (hsplit : total = left + middle + right)
    (hlarge : ((n : ℚ) - 30) * d < (total : ℚ))
    (hleft : (left : ℚ) ≤ κ * d) (hmiddle : (middle : ℚ) < 46 * d) :
    (30 : ℚ) * d < (right : ℚ) := by
  have hnQ : (396 : ℚ) ≤ n := Nat.cast_le.mpr hn
  have hbudget : (30 : ℚ) ≤ (n : ℚ) - κ - 76 := by
    linarith only [hnQ, hκ]
  have hbudgetMul := mul_le_mul_of_nonneg_right hbudget
    (Nat.cast_nonneg d : (0 : ℚ) ≤ d)
  have hsum : (total : ℚ) = (left : ℚ) + middle + right := by
    rw [hsplit, Nat.cast_add, Nat.cast_add]
  have hremaining : ((n : ℚ) - κ - 76) * d < (right : ℚ) := by
    rw [sub_mul, sub_mul]
    rw [sub_mul] at hlarge
    linarith only [hlarge, hleft, hmiddle, hsum]
  exact hbudgetMul.trans_lt hremaining

/-- An actual output suffix of uR shorter than R plus thirty periods lies
strictly inside the original right frontier yR. Both suffix positions refer
to the same literal word; scalar bounds alone do not identify a cut. -/
theorem preparation_short_output_suffix_strict {α : Type*}
    (n d : ℕ) (κ : ℚ) (u x Q y R output : List α)
    (hn : 396 ≤ n) (hκ : κ ≤ (n : ℚ) / 2 + 89)
    (hsplit : u = x ++ Q ++ y)
    (hlarge : ((n : ℚ) - 30) * d < (u.length : ℚ))
    (hx : (x.length : ℚ) ≤ κ * d) (hQ : (Q.length : ℚ) < 46 * d)
    (houtput : output <:+ u ++ R)
    (hshort : output.length < R.length + 30 * d) :
    output <:+ y ++ R ∧ output.length < (y ++ R).length := by
  have hlength : u.length = x.length + Q.length + y.length := by
    rw [hsplit, List.length_append, List.length_append]
  have hy := preparation_right_overlap_length_gt n d u.length x.length Q.length y.length κ
    hn hκ hlength hlarge hx hQ
  have hthirty : 30 * d < y.length := by
    have hscale : (30 : ℚ) ≤ (30 : ℚ) := by norm_num
    have hscaled := mul_le_mul_of_nonneg_right hscale
      (Nat.cast_nonneg d : (0 : ℚ) ≤ d)
    have hq : (30 : ℚ) * d < (y.length : ℚ) := hscaled.trans_lt hy
    exact_mod_cast hq
  have hysuffix : y ++ R <:+ u ++ R := by
    refine ⟨x ++ Q, ?_⟩
    rw [hsplit]
    simp only [List.append_assoc]
  have hstrict : output.length < (y ++ R).length := by
    rw [List.length_append]
    omega
  exact ⟨List.suffix_of_suffix_length_le houtput hysuffix hstrict.le, hstrict⟩

end BurnsideX.Proof
