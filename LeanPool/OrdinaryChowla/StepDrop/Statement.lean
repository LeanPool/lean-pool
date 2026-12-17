/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Affine
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization
public import LeanPool.OrdinaryChowla.Progressions.Estimates.PetalComparisonTree

/-! # The univariate central-direction subgroup criterion -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- A spanning list in the original rational basis. Repetitions and
zero entries permit a fixed length even when the rank drops. -/
def Small (K : LieSubalgebra ℚ L) (p : ℝ) : Prop :=
  ∃ v : Fin d → L, Submodule.span ℚ (Set.range v) = K.toSubmodule ∧
    ∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ p

/-- The middle polynomial is valued in the realification of K. -/
def Inside (K : LieSubalgebra ℚ L) (b : PolyGroup D.filtration.realification) : Prop :=
  ∀ α, coefficients (b.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α ∈
    realificationLieSubalgebra K

/-- Uniform slow and rational costs with an exact identity before evaluating. -/
def Split (g : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ L) (H p : ℝ) :
    Prop :=
  ∃ (E b R : PolyGroup D.filtration.realification) (m : ℕ),
    E * b * R = g ∧
    D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E ∧
    0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ D.filtration.PolynomialRationalGrid D.basis wt m R ∧
    Inside D K b

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The subgroup cannot contain any central translation for which the
observable is an eigenfunction with nontrivial eigenvalue. -/
def Avoids (T : D.Niltest wt) (K : LieSubalgebra ℚ L) : Prop :=
  ∀ z : D.RealGroup, z.coord ∈ realificationLieSubalgebra K → (∀ x, Commute z x) →
    ∀ u : ℂ, (∀ x, T.observable (z • x) = u * T.observable x) → u = 1

/-- Polynomial coordinates of the trajectory underlying a niltest. -/
abbrev traj (T : D.Niltest wt) : PolyGroup D.filtration.realification :=
  D.filtration.realification.polynomialOrbitCoordinates wt T.orbit

/-- A controlled subalgebra avoids the prohibited directions and splits the trajectory. -/
def Conclusion (T : D.Niltest wt) (H p : ℝ) : Prop :=
  ∃ K : LieSubalgebra ℚ L, Small D K p ∧ Avoids D T K ∧ Split D (traj D T) K H p

/-- Lower bound on the norm of the mean of the test on an arithmetic progression. -/
def Bias (T : D.Niltest wt) (a : ℤ) (q n : ℕ) (p : ℝ) : Prop :=
  Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => a + (q : ℤ) * i)‖

universe u

/-- Existence statement in degree s with a uniform exponent C. The
dimension, basis heights, stride, translation and density may all vary. -/
def Criterion (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (a : ℤ) (q n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p + C) ^ C) ≤ H →
    |(a : ℝ)| ≤ Real.exp p * H → 0 < q → (q : ℝ) ≤ Real.exp p →
    Real.exp (-p) * H ≤ n → (n : ℝ) ≤ Real.exp p * H → Bias D T a q n p →
    Conclusion D T H ((p + C) ^ C)

end Chowla.StepDrop
