/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.MCash
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Envelope

/-! # Size parameters of a stage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

/-- Parameters for the finite Geo construction: primary size `n` (also
`Stage.N` in the reals), auxiliary `L` much larger, and number `half` of
phase positions. At instantiation `n` corresponds to `Geo.N0` (not `Geo.n`). -/
structure Stage where
  /-- The natural number size `n` of the stage, a power of two at least `2^40`. -/
  n : ℕ
  /-- The auxiliary real size `L`, very large relative to `n` and at most `exp n`. -/
  L : ℝ
  /-- The number of phase positions, between `1` and `L`. -/
  half : ℕ
  lower : 2^40 ≤ (n : ℝ)
  dyadic : ∃ i : ℕ, n = 2^i
  gap : (((n : ℝ)^500)^10000) ≤ L
  compact : L ≤ Real.exp n
  half_pos : 1 ≤ (half : ℝ)
  half_le : (half : ℝ) ≤ L

namespace Stage

variable (p : Stage)

/-- The environment `envelope p.n p.L` of the stage. -/
def e : Housing.Env := envelope p.n p.L

/-- The parameter `n ^ 500`. -/
def A : ℕ := p.n ^ 500
/-- The parameter `n ^ 100`. -/
def w : ℕ := p.n ^ 100
/-- The parameter `n ^ 120`. -/
def marker : ℕ := p.n ^ 120
/-- The parameter `n ^ 140`. -/
def spec : ℕ := p.n ^ 140
/-- The parameter `n ^ 90`. -/
def cat : ℕ := p.n ^ 90

/-- Cast alias. -/
def N : ℝ := p.n

attribute [scoped lcash_rule] lower half_pos

@[scoped lcash_rule lhs] theorem cast_N : p.N = (p.n : ℝ) := rfl

@[scoped lcash_rule lhs] theorem cast_d : (p.e.d : ℝ) = p.N ^ 200 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_A : (p.A : ℝ) = p.N ^ 500 := Nat.cast_pow _ _

-- Unfolding would make unification evaluate powers with exponent 500.
attribute [irreducible] A

@[scoped lcash_rule lhs] theorem cast_w : (p.w : ℝ) = p.N ^ 100 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_marker : (p.marker : ℝ) = p.N ^ 120 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_spec : (p.spec : ℝ) = p.N ^ 140 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_cat : (p.cat : ℝ) = p.N ^ 90 := Nat.cast_pow _ _

@[scoped lcash_rule] theorem gap_A : (p.A : ℝ)^10000 ≤ p.L := by rw [cast_A]; exact p.gap

attribute [scoped lcash_rule lhs] half_le

theorem N_pos : 0 < p.N := by mcash only
theorem L_pos : 0 < p.L := by mcash only
theorem A_pos : 0 < p.A := by mcash only
theorem A_pos' : 0 < (p.A : ℝ) := by mcash only

/-- Also positivity in variable exponent rules. -/
@[scoped lcash_rule] theorem power_sign (x : ℝ) (m : ℕ) :
    x ^ m = x ^ m ∧ (x ≤ 0 ∨ 0 < x^m) := by
  exact ⟨rfl,(le_or_gt x 0).imp_right (fun h => pow_pos h m)⟩

open Lean.Parser.Tactic
/-- Scale arithmetic, uses scoped lcash rules (Stage). -/
syntax &"grows" optConfig (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic
macro_rules
| `(tactic| grows $c:optConfig $[[$ts,*]]? $[unfold [$ds,*]]?) =>
  `(tactic| mcash $c:optConfig only $[[$ts,*]]? $[unfold [$ds,*]]?)

end Stage
end OAI.NumberTheory.EllipticRank.Geo
