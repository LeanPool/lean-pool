/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

/-!
# §0  Definitions and conventions

* `dist1 x`            : `‖x‖`, the distance from the real `x` to the nearest integer.
* `HasLR v`            : the LR property of `v : Fin K → ℕ` (some `t` with `‖t v_i‖ ≥ 1/(K+1)` for
  all `i`).
* `IsCounterexample v` : positive coordinates and no LR property.
* `IsPrimitive v`      : the only common divisor of the coordinates is `1`.
* `LRC m`              : every set of `m` distinct positive integers has the LR property.
* `HypH K`             : hypothesis (H_K), i.e. `LRC m` for every `m < K`.

`LRC` is stated for finite *sets*; this is literally "m distinct positive integers".  The form of
(H_K) "valid for repeated values" is obtained by applying it to the set of values (see
`Shift.lean`).
-/

@[expose] public section

namespace LonelyRunner

/-- `‖x‖`: distance from the real `x` to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

theorem dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

/-- `‖x‖ ≤ |x - z|` for every integer `z`. -/
theorem dist1_le_abs_sub_int (x : ℝ) (z : ℤ) : dist1 x ≤ |x - z| := round_le x z

/-- `‖x + n‖ = ‖x‖` for integers `n`. -/
theorem dist1_add_int (x : ℝ) (n : ℤ) : dist1 (x + n) = dist1 x := by
  unfold dist1
  apply le_antisymm
  · calc |x + (n : ℝ) - round (x + (n : ℝ))|
        ≤ |x + (n : ℝ) - ((round x + n : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by congr 1; push_cast; ring
  · calc |x - round x|
        ≤ |x - ((round (x + (n : ℝ)) - n : ℤ) : ℝ)| := round_le _ _
      _ = |x + (n : ℝ) - round (x + (n : ℝ))| := by congr 1; push_cast; ring

/-- `‖-x‖ = ‖x‖`. -/
theorem dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  unfold dist1
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by
        rw [show -x - ((-round x : ℤ) : ℝ) = -(x - (round x : ℝ)) by push_cast; ring, abs_neg]
  · calc |x - round x| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le _ _
      _ = |-x - round (-x)| := by
        rw [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - (round (-x) : ℝ)) by push_cast; ring, abs_neg]

/-- The LR property: some time `t` has `‖t v_i‖ ≥ 1/(K+1)` for all `i`. -/
def HasLR {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∃ t : ℝ, ∀ i, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v i : ℝ))

/-- A counterexample: positive coordinates, no LR property. -/
def IsCounterexample {K : ℕ} (v : Fin K → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ ¬ HasLR v

/-- Primitive: gcd of the coordinates is `1`. -/
def IsPrimitive {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∀ n : ℕ, (∀ i, n ∣ v i) → n = 1

/-- `LRC(m)`: every `m` distinct positive integers have the LR property. -/
def LRC (m : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = m → (∀ a ∈ s, 0 < a) →
    ∃ t : ℝ, ∀ a ∈ s, 1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))

/-- Hypothesis (H_K): `LRC(m)` for every `m < K`. -/
def HypH (K : ℕ) : Prop := ∀ m, m < K → LRC m

end LonelyRunner
