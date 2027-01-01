/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.SpeedSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Paid

/-!
# Junction of Tag acceleration, diagonal system and closing barrier
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

open scoped Classical in
/-- The unit vector in coordinate `t.2`, with sign `1` or `-1` according to `t.1`. -/
def pole {k : ℕ} (t : Tip k) : Point k :=
  EuclideanSpace.single t.2 (if t.1 then (1 : ℝ) else -1)

open scoped Classical in
/-- Each tip sees its rail assignment. -/
def railView (k : ℕ) (A : Type) : View (Point k) (Tip k → A) :=
  View.pi fun t => View.atom (pole t) A

open scoped Classical in
/-- `1` if the values of `x` on the two sides agree in every coordinate, and `0` otherwise. -/
def returnRail {k : ℕ} {A : Type} (x : Tip k → A) : ℚ :=
  if ∀ i, x (false, i) = x (true, i) then 1 else 0

namespace Scale

variable (c : Scale)

open scoped Classical in
/-- The full price, `2 * k * E`. -/
@[oom_hint] def fullPrice := 2 * c.k * c.E
open scoped Classical in
/-- The speed saving, `E / r ^ 100`. -/
@[oom_hint] def speedSave := c.E / c.r ^ ⌜100⌝
open scoped Classical in
/-- The trip saving, `E / r ^ 500`. -/
@[oom_hint] def tripSave := c.E / c.r ^ ⌜500⌝

open scoped Classical in
/-- The pole of the tip assigned to the page of slot `s` by the partition. -/
def slotPole (π : c.Partition) (s : c.Slot) : Point c.k := pole (π s.1).1

open scoped Classical in
/-- The view placing each socket entry at its slot's pole, for every tick. -/
def socketView (π : c.Partition) : View (Point c.k) (c.Tick → c.Socket) :=
  View.pi fun _ => View.pi fun s => View.atom (c.slotPole π s) (Bits c.q)

open scoped Classical in
/-- Accelerator goal. Product of taggable workers ≈ fast + cheap,
where cheap means significant price saving compared to a return-rail price. -/
def Speed : Prop :=
  ∀ (π : c.Partition) (w : c.Worker), c.Taggable w →
    ∃ (f : c.Fast) (d : (c.Tick → c.Input) → ℚ),
      (∀ x, Near (c.r ^ 5 * c.E) (∏ t, w (x t)) (f.eval x + d x)) ∧
      (∀ x, |d x| ≤ 2 ^ (c.E * c.s ^ ⌜400⌝)) ∧
      ∀ s : c.Tick → c.Setting,
        Paid (c.socketView π) (fun x => d (fun t => (s t, x t)))
          ((c.fullPrice : ℝ) - c.speedSave)

open scoped Classical in
/-- Cheap trip from pole to pole, up to small and divisible errors. -/
def Trip : Prop :=
  ∃ n ≤ c.E, c.E ≤ n + c.E / c.r ^ ⌜900⌝ ∧
  ∃ (A : Type) (_ : Finite A), Nat.card A = 2 ^ n ∧
  ∃ d : (Tip c.k → A) → ℚ,
    (∀ x, Near (c.r * c.E) (returnRail x) (d x)) ∧
    (∀ x, |d x| ≤ 2 ^ (c.E * c.s ^ ⌜500⌝)) ∧
    Paid (railView c.k A) d ((c.fullPrice : ℝ) - c.tripSave)

end Scale

end OAI.NumberTheory.HeckeWeil.Flats
