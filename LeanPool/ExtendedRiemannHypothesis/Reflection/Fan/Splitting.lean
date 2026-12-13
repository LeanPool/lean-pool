/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Basic
public import LeanPool.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import LeanPool.ExtendedRiemannHypothesis.Primes.Digit.Defs
public import LeanPool.ExtendedRiemannHypothesis.Label.Holds
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Birth.Defs

/-!
# Integer splitting theorem: statement

Exact additive bin decomposition, with holding cells and width bounds.
Uniform over previously existing data in the centered label tensor.
-/

@[expose] public section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

/-- The specification of a binary gate for cells `A,B`. -/
abbrev Binary (K : Type) [Field K] (Q : ℝ) (A B : Cell) : Prop :=
  ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q ^ 4 →
    (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
    Can S (1 / Q ^ 160) fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn ↑(U ⊔ A) (fun e => (y e).1) ∧
      T.center.HoldsOn ↑(U ⊔ B) (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * Real.log Q)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * Real.log Q)

/-- Splitting availability at size parameter `Q`. -/
structure Splitting (K : Type) [Field K] [NumberField K] (Q : ℝ) : Prop where
  /-- Fan split with common walls; the outputs sum in the ring
  itself, not just in a quotient. -/
  split {n : ℕ} (f : Fan n) (hn : n ≤ Q) : ∃ wall : Bin n → Cell,
    (∀ i P, P ∉ f.inside i → Q * ‖P‖ ≤ (wall i).support P) ∧
    ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q →
      (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
      Can S (1 / Q) fun T g (y : T.E → Bin n → 𝓞 K) =>
        (∀ e, ∑ i, y e i = x (g e)) ∧
        (∀ i, T.center.HoldsOn ↑(U ⊔ wall i) (fun e => y e i)) ∧
        ∀ e i, WidthLE (y e i) (h + 10000 * Real.log Q ^ 2)
  /-- A binary split with specific tips, for the gap construction. -/
  gap : Binary K Q
    (Cell.seg !₂[3 * Q ^ 10, -(Q ^ 210)])
    (Cell.seg !₂[3 * Q ^ 10,   Q ^ 210])

/-- Integer splitting theorem. -/
abbrev SplittingThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ Q ≥ C, Splitting K Q

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
