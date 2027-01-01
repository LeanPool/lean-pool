/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput

/-!
# Two-start tests for a marker-free interval

An oriented pair of starts is encoded by two endpoint exponents, a first visible level and an
auxiliary exponent. The tests append zero or one on the two address tracks.
-/

@[expose] public section

namespace FactorBound.PowerTests

/-- Marker avoidance at scale L for the specified offset x equal to zero or one. -/
def clear (L a n x : ℕ) : Prop :=
  (x = 0 ∧ a % L ≠ 0 ∧ a % L + n ≤ L) ∨ (x = 1 ∧ a % L + n < L)

/-- Either the starts align or both intervals avoid the marker. -/
def acceptsAt (L a b n x y : ℕ) : Prop :=
  (x = y ∧ a % L = b % L) ∨ (clear L a n x ∧ clear L b n y)

/-- Chosen levels and offsets for the quartic family. The first level
admits g strictly below tau-1 and two independent endpoints at or above tau. -/
abbrev Code (s : ℕ) :=
  Σ u : Fin s, Fin (u.val-1) × Fin (s-u.val) × Fin (s-u.val)

variable {s : ℕ}

/-- Exponent of the lower-order summand of the common length. -/
def g (w : Code s) : ℕ := w.2.1.val

/-- First level at which the oriented test succeeds. -/
def tau (w : Code s) : ℕ := w.1.val

/-- Exponent of the first start. -/
def A (w : Code s) : ℕ := tau w + w.2.2.1.val

/-- Exponent of the endpoint on the other track. -/
def B (w : Code s) : ℕ := tau w + w.2.2.2.val

/-- Common length in the oriented construction. -/
def n (k : ℕ) (w : Code s) : ℕ := k^(tau w-1) + k^(g w)

/-- Start of the first factor. -/
def a (k : ℕ) (w : Code s) : ℕ := k^(A w)

/-- Start of the second factor, obtained by subtracting the common length. -/
def b (k : ℕ) (w : Code s) : ℕ := k^(B w) - n k w

/-- The oriented acceptance test at a chosen level. -/
abbrev test (k : ℕ) (w : Code s) (l x y : ℕ) : Prop :=
  acceptsAt (k^l) (a k w) (b k w) (n k w) x y

end FactorBound.PowerTests
