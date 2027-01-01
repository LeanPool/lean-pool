/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Particle.Pin
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Particle.Picks

/-! # Clocks and span arithmetic -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset

open scoped Classical in
/-- Numerical parameters `e`, `M`, `T`, `N`, `r` of a clock. -/
structure Clock where
  /-- The real numerical parameter `e` of the clock. -/
  e : ℝ
  /-- The real numerical parameter `M` of the clock. -/
  M : ℝ
  /-- The natural number parameter `T` of the clock. -/
  T : ℕ
  /-- The natural number parameter `N` of the clock. -/
  N : ℕ
  /-- The natural number parameter `r` of the clock. -/
  r : ℕ

open scoped Classical in
/-- The clock satisfies its budget condition, `r ≥ 3` and `2M < (1+e)^T`. -/
def Clock.OK (c : Clock) : Prop :=
  Budget c.e c.M c.N c.r ∧ 3 ≤ c.r ∧ 2*c.M < (1+c.e)^c.T

open scoped Classical in
/-- The span `r ^ ((9 + 20 T)^n)`. -/
def Clock.span (c : Clock) (n : ℕ) :=
  c.r ^ ((9 + 20*c.T)^n)

namespace Clock.OK
variable {c : Clock}

open scoped Classical in
theorem span_mono (ok : c.OK) : Monotone c.span := by
  have := ok.2.1
  intro n m h
  unfold span
  gcongr

open scoped Classical in
theorem room (ok : c.OK) (n : ℕ) : c.r ≤ c.span n := by
  simpa [span] using ok.span_mono (Nat.zero_le n)

open scoped Classical in
theorem budget (ok : c.OK) {k} (h : k ≤ c.N) (n : ℕ) :
    Budget c.e c.M k (c.span n) := by
  have b := ok.1
  refine ⟨b.pos,b.small,b.one,b.two.trans (ok.room n),
    h.trans (b.many.trans (ok.room n)),?_⟩
  refine le_trans ?_ (le_trans b.detail ?_)
  · have : 0 ≤ c.M := zero_le_one.trans b.one
    gcongr
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ok.room n)) b.pos.le

open scoped Classical in
theorem split (ok : c.OK) {k} (h : k ≤ c.N) (n : ℕ) :
    (k+1)*(c.span n)^(7+20*c.T) ≤ c.span (n+1) := by
  have b := ok.budget h n
  have sq : k+1 ≤ (c.span n)^2 := by nlinarith [b.many,b.two]
  refine (Nat.mul_le_mul_right _ sq).trans_eq ?_
  rw [← pow_add]
  unfold span
  rw [← pow_mul,pow_succ (9+20*c.T) n, ← add_assoc]

end Clock.OK
end OAI.NumberTheory.EllipticRank.Particle
