/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cyclic.FiberGlobal
import LeanPool.BealConjecture.Numerics

/-! # Fiber Numbers in the Cyclic development -/

public section

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Shape

lemma expense_six : six.expense 1 ≤ 3.002 := by
  simp only [expense, delta, e, s, reduceCtorEq, ↓reduceIte, Nat.cast_one, one_pow, d, k,
    Nat.cast_ofNat, n, mul_one, budget, q, totalLoss]
  beal_num

lemma valid_six : six.Valid 3 0.40026 := by
  constructor
  · simp only [minM, reduceCtorEq, ↓reduceIte, Std.le_refl]
  · simp only [cap]
    beal_num
  · simp only [unitGain, score, weightLog, s, reduceCtorEq, ↓reduceIte, q, Nat.ofNat_nonneg,
      Real.sqrt_div, mul_one, same, decide_false]
    beal_num

lemma expense_four : four.expense 1 ≤ 2.020 := by
  simp only [expense, delta, e, s, ↓reduceIte, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, d, k, reduceCtorEq, Nat.cast_ofNat, n, Nat.cast_one,
    mul_one, budget, q, totalLoss]
  beal_num

lemma expense_three : three.expense 1 ≤ 1.586 := by
  simp only [expense, delta, e, s, reduceCtorEq, ↓reduceIte, Nat.cast_one, one_pow, d, k, n,
    Nat.cast_ofNat, one_mul, mul_one, budget, q, totalLoss]
  beal_num

lemma valid_four : four.Valid 4 0.54638 := by
  constructor
  · simp only [minM, ↓reduceIte, Std.le_refl]
  · simp only [cap]
    beal_num
  · simp only [unitGain, score, weightLog, s, ↓reduceIte, neg_zero, zero_div, Real.exp_zero, q,
      Nat.ofNat_nonneg, Real.sqrt_div, one_mul, mul_one, same, reduceCtorEq, decide_false]
    beal_num

lemma valid_three : three.Valid 7 0.70260 := by
  constructor
  · simp only [minM, reduceCtorEq, ↓reduceIte]
    norm_num
  · simp only [cap, one_mul]
    beal_num
  · simp only [unitGain, score, weightLog, s, reduceCtorEq, ↓reduceIte, q, Nat.ofNat_nonneg,
      Real.sqrt_div, mul_one, same, decide_true]
    beal_num

lemma d_three : three.d = 3 := by simp [d, k, s, n]
lemma d_four : four.d = 4 := by simp [d, k, s, n]; norm_num
lemma d_six : six.d = 6 := by simp [d, k, s, n]; norm_num

end OAI.NumberTheory.Beal.Cyclic.Fiber
