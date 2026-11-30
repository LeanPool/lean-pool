/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Target -/

@[expose] public section

noncomputable section

namespace Hilbert16Target

/-- The real plane with coordinates indexed by Fin 2. -/
abbrev Plane := Fin 2 → ℝ
/-- Two real bivariate polynomials giving a planar vector field. -/
abbrev PolynomialVectorField := Fin 2 → MvPolynomial (Fin 2) ℝ

/-- Evaluate both coordinate polynomials at a point of the plane. -/
def fieldValue (X : PolynomialVectorField) (x : Plane) : Plane :=
  fun i => MvPolynomial.eval x (X i)

/-- Sum of the two coordinate partial derivatives of the vector field. -/
def divergence (X : PolynomialVectorField) (x : Plane) : ℝ :=
  ∑ i : Fin 2, MvPolynomial.eval x (MvPolynomial.pderiv i (X i))

/-- A nonconstant solution of the vector field with positive period. -/
def PeriodicSolution (X : PolynomialVectorField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧
  (∀ t, HasDerivAt γ (fieldValue X (γ t)) t) ∧ ∃ s t, γ s ≠ γ t

/-- The image of a nonconstant periodic solution. -/
def PeriodicOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ), PeriodicSolution X γ T ∧ Set.range γ = O

/-- A periodic orbit with an open neighborhood containing no other full periodic orbit. -/
def IsolatedOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ O ⊆ U ∧
    ∀ O' : Set Plane, PeriodicOrbit X O' → O' ⊆ U → O' = O

/-- For a planar periodic orbit the transverse multiplier is the exponential
of the divergence integral over the period. -/
def HyperbolicLimitCycle (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  IsolatedOrbit X O ∧ ∃ (γ : ℝ → Plane) (T : ℝ),
    PeriodicSolution X γ T ∧ Set.range γ = O ∧
    (∫ t in (0 : ℝ)..T, divergence X (γ t)) ≠ 0

/-- 2.221004, expressed exactly as a rational real exponent. -/
def exponent : ℝ := (555251 : ℝ) / 250000

/-- Finite witnesses for the asymptotic Hilbert-number lower bound. -/
def MainClaim : Prop :=
  ∃ (c : ℝ) (D₀ : ℕ), 0 < c ∧ ∀ D : ℕ, D₀ ≤ D →
    ∃ (X : PolynomialVectorField) (k : ℕ) (O : Fin k → Set Plane),
      (∀ i, (X i).totalDegree ≤ D) ∧
      c * (D : ℝ) ^ exponent ≤ (k : ℝ) ∧
      Function.Injective O ∧ ∀ j, HyperbolicLimitCycle X (O j)

end Hilbert16Target
