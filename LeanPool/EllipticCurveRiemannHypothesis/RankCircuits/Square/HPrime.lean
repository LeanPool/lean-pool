/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Analytic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Trop

/-! # Hyper-primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA

/-- Internal primes index. Use `p : HPrime` for dot notation. -/
abbrev hPrimes : NSA.Obj := fixed Nat.Primes
/-- The type of hyper-primes `hPrimes`. -/
abbrev HPrime : Type := hPrimes

namespace HPrime

variable (p : HPrime)

/-- The internal natural number underlying `p`. -/
@[internal] def nat : ℕˢ := ★(p.val)
/-- The nonstandard real number `p.nat`. -/
@[internal] def num : ℝˢ := p.nat
/-- The nonstandard logarithm of `p.num`. -/
@[internal] def log : ℝˢ := hlog p.num

theorem nat_two_le : 2 ≤ p.nat := by
  standardize
  exact p.property.two_le

@[trop_trigger num] theorem num_two_le : 2 ≤ p.num := by
  standardize
  exact_mod_cast p.property.two_le

theorem nat_pos : 0 < p.nat := lt_of_lt_of_le (by norm_num) p.nat_two_le
theorem num_pos : 0 < p.num := by trop

@[trop_trigger log] theorem log_bounds : 1/2 ≤ p.log ∧ p.log ≤ p.num := by
  have h := p.num_two_le
  standardize with h
  constructor
  · have t : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    exact t.trans (Real.log_le_log (by norm_num) h)
  · exact Real.log_le_self (by linarith)

theorem log_pos : 0 < p.log := by trop

end HPrime
end OAI.NumberTheory.RankCircuits
