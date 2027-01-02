/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Hop
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Projection
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Price

/-! # Bit-vector signals and capacities -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open ANG Wind

open scoped Classical in
/-- The type `ZMod 2` of digits. -/
abbrev Dig := ZMod 2
open scoped Classical in
/-- The type `ZMod (2 ^ k)` of `k`-bit vectors. -/
abbrev Bits (k : ℕ) := ZMod (2 ^ k : ℕ)

variable {ι : Type} [Fintype ι]
variable {E : Studio ι} {k : ℕ}

open scoped Classical in
/-- Gate per slot. -/
def Problem.slot (A : Problem ι) (f : A.X → E.Ω → Bits k)
    (g : A.Y → E.Ω → Dig) (z : A.Z) : E.Ω → Bits k :=
  ∑ᶠ x, ∑ᶠ y, if A.edge x y z
    then proj (A.sz z) (fun t => f x t * (g y t).val)
    else 0

namespace Drum

variable {R I : Type}

open scoped Classical in
/-- The type of functions `R → I → A.X → Bits k`. -/
abbrev X (A : Problem ι) (R I : Type) (k : ℕ) := R → I → A.X → Bits k
open scoped Classical in
/-- The type of functions `R → A.Y → Dig`. -/
abbrev Y (A : Problem ι) (R : Type) := R → A.Y → Dig
open scoped Classical in
/-- The type of functions `R → I → A.Z → Bits k`. -/
abbrev Z (A : Problem ι) (R I : Type) (k : ℕ) := R → I → A.Z → Bits k

open scoped Classical in
/-- Gate with `R` shards and `I` horizontal repeats. -/
def output (A : Problem ι) (f : E.Ω → X A R I k) (g : E.Ω → Y A R) :
    E.Ω → Z A R I k :=
  fun t r i z => A.slot (fun x s => f s r i x) (fun y s => g s r y) z t

open scoped Classical in
/-- The capacity `Nat.card R * Nat.card I * k * Real.log 2 * (∑ᶠ x, (A.sx x).mass) * (E.D / E.Z)` of
the `X` signals. -/
def xCap (E : Studio ι) (A : Problem ι) (R I : Type) (k : ℕ) : ℝ :=
  Nat.card R * Nat.card I * k * Real.log 2 * (∑ᶠ x, (A.sx x).mass) * (E.D / E.Z)

open scoped Classical in
/-- The capacity `Nat.card R * Real.log 2 * (∑ᶠ y, (A.sy y).mass) * (E.D / E.Z)` of the `Y` signals.
-/
def yCap (E : Studio ι) (A : Problem ι) (R : Type) : ℝ :=
  Nat.card R * Real.log 2 * (∑ᶠ y, (A.sy y).mass) * (E.D / E.Z)

open scoped Classical in
/-- Range narrowed for the last step (through the given values of `a,b`). -/
structure Ready (A : Problem ι) (k : ℕ) (a b M claim : ℝ) : Prop where
  cert : ACT.Activates A M claim ∨ Hop.Activates A M claim
  range : A.Range a b
  a_pos : 0 < a
  a_le : a ≤ b
  b_le : b ≤ 1/2
  narrow : (b-a)*(2*k) ≤ 1
  k_pos : 0 < k

open scoped Classical in
/-- Output entropy lower bound before leakage. -/
def val (E : Studio ι) (R I : Type) (k : ℕ) (a b claim : ℝ) : ℝ :=
  (1 - (b-a)*(2*k)) * (Nat.card R * Nat.card I * k * claim) * (E.D / E.Z)

end Drum

open Drum

open scoped Classical in
/-- Activation inequality to hold on the studios obtained from
the chosen pressure arena. -/
structure Spirit (E : Studio ι) : Prop where
  lower {A : Problem ι} {k : ℕ} {a b M claim : ℝ} {R I : Type} [Finite R] [Finite I]
    {τ : E.lex.Trace} {G : Exact E.Ω}
    {f : E.Ω → X A R I k} {g : E.Ω → Y A R} :
    Drum.Ready A k a b M claim →
    Nat.card I * k ≤ M →
    τ.Good G →
    τ.Live G f →
    τ.Live G g →
    (∀ r i x, Typed (A.sx x) (fun t => f t r i x)) →
    (∀ r y, Typed (A.sy y) (fun t => g t r y)) →
    Drum.val E R I k a b claim ≤ τ.H G (output A f g) +
      (2*k + 1/a) * (xCap E A R I k + yCap E A R - τ.H G (fun t => (f t, g t)))

end OAI.NumberTheory.EllipticRank.Apex
