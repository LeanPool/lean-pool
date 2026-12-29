/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Algebra.Order.Field.Basic

/-!
# Coarse magnitude comparisons

Generic notation for estimates in ordered fields (e.g. hyperreals).
The tactic `trop` proves goals in these relations, or in exact order or equality,
by comparing signs and orders of magnitude.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K]

/-- Comparison up to arbitrary polynomial in parameter g.
At bounded g (such as 2) this is the big-O comparison. -/
def Grow (g x y : K) : Prop := ∃ n : ℕ, |x| ≤ max 2 |g| ^ n * |y|

/-- `x ≼ₐ[g] y`: comparison up to a polynomial in `g`. -/
scoped notation:50 x:51 " ≼ₐ[" g "] " y:51 => Grow g x y
/-- `x ≼ y`: comparison up to an absolute constant. -/
scoped notation:50 x:51 " ≼ " y:51 => Grow 2 x y

/-- Strict comparison: smaller even after multiplying by any polynomial in g.
At bounded g this is little-o *and* y ≠ 0. -/
def Much (g x y : K) : Prop := ¬ y ≼ₐ[g] x

/-- `x ≺ₐ[g] y`: strict comparison against every polynomial in `g`. -/
scoped notation:50 x:51 " ≺ₐ[" g "] " y:51 => Much g x y
/-- `x ≺ y`: strict comparison against every absolute constant. -/
scoped notation:50 x:51 " ≺ " y:51 => Much 2 x y

/-- Order up to a negligible additive error. -/
def AlmostLE (g x y : K) : Prop := max (x - y) 0 ≺ₐ[g] 1

/-- Equality up to a negligible additive error. -/
def AlmostEq (g x y : K) : Prop := x - y ≺ₐ[g] 1

/-- `x ≤ₐ[g] y`: order up to a negligible additive error. -/
scoped notation:50 x:51 " ≤ₐ[" g "] " y:51 => AlmostLE g x y
/-- `x =ₐ[g] y`: equality up to a negligible additive error. -/
scoped notation:50 x:51 " =ₐ[" g "] " y:51 => AlmostEq g x y

end OAI.NumberTheory.RankCircuits.Growth
