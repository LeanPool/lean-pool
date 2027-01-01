/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.AEP.Act
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.AEP.Couple

/-! # Bit strings and codes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open Leaf

open Real

open scoped Classical in
/-- Size conditions used throughout. -/
structure Ready (S I : Type) (B : ℕ) (q : ℝ) : Prop where
  big : 1000 ≤ q
  range : log (Nat.card S) ≤ q
  many : q^20 ≤ B
  bits : B * (log (Nat.card S) / log 2) + Real.sqrt B ≤ Nat.card I

open scoped Classical in
/-- The type `I → Bool` of bit strings indexed by `I`. -/
abbrev Bits (I : Type) := I → Bool

open scoped Classical in
/-- Balanced reading: recode packet, then read bit set. -/
abbrev Code (I : Type) := Perm (Bits I) × Finset I

variable {S I A J : Type}

open scoped Classical in
/-- Output bits. -/
def read (c : Code I) (p : Bits I) (i : c.2) : Bool :=
  c.1 p i

open scoped Classical in
/-- Nested partitions (first coarser). -/
def Sub (c d : Code I) := Factors (read c) (read d)

open scoped Classical in
/-- The code `c` with its permutation component multiplied by `p`, namely `(c.1 * p, c.2)`. -/
def pull (c : Code I) (p : Perm (Bits I)) : Code I :=
  (c.1 * p,c.2)

open scoped Classical in
/-- Rate (nats per source repetition within batch). -/
def weight (B : ℕ) (c : Code I) : ℝ := c.2.card * log 2 / B

open scoped Classical in
/-- Common balanced refinement, allowing tiny-support repairs. -/
def Both [Finite I] (B : ℕ) (q r : ℝ) (c d : Code I) : Prop :=
  ∃ (u : Code I) (s t : Perm (Bits I)),
    weight B u ≤ r + 4/q^2 ∧
    Sub (pull c s) u ∧ Sub (pull d t) u ∧
    miss s id ≤ exp (-q) ∧ miss t id ≤ exp (-q)

variable (I) [Finite S] [Nonempty S] [Finite I]

open scoped Classical in
/-- Decode source batch on full blocks (`place`). -/
def harvest (S : Type) [Finite S] (B : ℕ) :
    Bits I → Option (Fin B → S) :=
  Function.extend (place S (Bits I) B) (fun x => some x.1) (fun _ => none)

open scoped Classical in
/-- Replicated reading. -/
def rep (B : ℕ) (X : S → A) (x : Fin B → S) : Fin B → A := X ∘ x

open scoped Classical in
/-- Raw reading on packet, with `none` on junk. -/
def raw (B : ℕ) (X : S → A) :=
  Option.map (rep B X) ∘ harvest I S B

open scoped Classical in
/-- Tiny base error. -/
def eps (q : ℝ) := exp (-(q^2))

variable {I}

open scoped Classical in
/-- Coarse replica code: decoder from X; low rate. -/
def Fits (B : ℕ) (q : ℝ) (X : S → A) (c : Code I) : Prop :=
  weight B c ≤ H X ∧ Costs (read c) (raw I B X) (10*q*eps q)

open scoped Classical in
/-- Selected encoder. -/
def enc (I : Type) [Finite I] (B : ℕ) (q : ℝ) (X : S → A) : Code I :=
  Classical.epsilon fun c => Fits B q X c ∧ H X ≤ weight B c + 4/q^2

end OAI.NumberTheory.RankCircuits.XTR.AEP
