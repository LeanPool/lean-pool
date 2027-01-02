/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Stage

/-! # Routes for simplex/digit tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

/-- A generator in the recognition step. -/
inductive Target (E : Curve) (g : ℕ)
  | sim (f : Sim E g)
  | digit (p : Nat.Primes)

variable {E : Curve} {g : ℕ}

namespace Target

/-- The value of a target in a tuner: its simplex or digit element. -/
def val {X : Type*} (S : Tuner E g X) : Target E g → X
  | .sim f => S.sim f
  | .digit p => S.digit p

/-- Admissibility as generator. -/
def Allowed (W : ℝ) : Target E g → Prop
  | .sim f => f.Fixed W
  | .digit p => E.PGood p

/-- The axis coefficients of a simplex target, and zero for a digit target. -/
def axisCoeff : Target E g → (Fin g → ℝ)
  | .sim f => f.c
  | .digit _ => 0

/-- The box mass over `W` times color degree for simplex targets, and `1` for digit targets. -/
def weight (W : ℝ) : Target E g → ℝ
  | .sim f => f.box.mass / (W * f.color.degree)
  | .digit _ => 1

/-- The band length of a simplex target, and `0` for a digit target. -/
def width : Target E g → ℝ
  | .sim f => f.box.ell
  | .digit _ => 0

/-- Theoretical call at strike u ≥ 0. -/
def call (W : ℝ) (f : Target E g) (u : ℝ) : ℝ :=
  f.weight W * Cube.moment 1 Finset.univ (Fin.cons 1 f.axisCoeff : Axis g → ℝ) u

/-- Replacement prices including the initial width discount. -/
def γ (W : ℝ) (f : Target E g) : Axis g → ℝ :=
  Fin.cons (Real.exp f.width / f.weight W) f.axisCoeff

/-- The quantity `f.γ W i + 1 / n`. -/
def β (W : ℝ) (n : ℕ) (f : Target E g) (i : Axis g) : ℝ :=
  f.γ W i + 1 / n

/-- Extra bounds required for replacements at this stage, holding eventually. -/
def Fits (depth n : ℕ) : Target E g → Prop
  | .sim f => f.color.depth ≤ depth ∧ 1 / (n : ℝ) ≤ f.box.h ∧ 1 / (n : ℝ) ≤ f.box.ell
  | .digit p => Real.log p.val ≤ n

end Target

/-- Every allowed target that fits a ready play with a usable deck has a route with slopes `f.β`. -/
class Navigate : Prop where
  route {E : Curve} {g} (s : Play E g) (h : s.Ready) (deck : Finset (Cluster E g))
      (ok : s.Usable Finset.univ deck)
      (tor : ∀ c ∈ deck, ∀ i, c.P i ∈ E.grid (2 ^ s.k))
      (f : Target E g) (good : f.Allowed s.W) (fits : f.Fits s.depth s.n)
      (bound : ∀ i, f.γ s.W i ≤ s.n) :
    s.Route (f.β s.W s.n) ⟨Finset.univ, deck, f.val s.S⟩

end OAI.NumberTheory.BSD.RADCOM.Find
