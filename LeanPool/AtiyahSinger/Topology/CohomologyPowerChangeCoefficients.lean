/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EvenCohomologyPolynomials
public import LeanPool.AtiyahSinger.Topology.SingularCohomologyChangeCoefficients

/-!
# Coefficient change of the original degree-two powers

Public module ID: M1624.

The integral power of a specified class maps to the same power of its image
over any commutative coefficient ring. The proof keeps the original cup
product and both canonical degree transports. This is used for the actual
tautological class in the projective bundle theorem over arbitrary rings.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open CategoryTheory

universe u

private theorem coefficientChange_degreeTransport (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (p q : ℕ) (h : p = q)
    (a : singularCohomology ℤ X p) :
    singularCohomologyChangeCoefficients R X q
      ((eqToIso (congrArg (singularCohomology ℤ X) h)).hom a) =
      (eqToIso (congrArg (singularCohomology R X) h)).hom
        (singularCohomologyChangeCoefficients R X p a) := by
  subst q
  rfl

private theorem coefficientChange_evenCup (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (p q : ℕ)
    (a : singularCohomology ℤ X (2 * p)) (b : singularCohomology ℤ X (2 * q)) :
    singularCohomologyChangeCoefficients R X (2 * (p + q))
      (singularCohomologyEvenCup ℤ X p q a b) =
      singularCohomologyEvenCup R X p q
        (singularCohomologyChangeCoefficients R X (2 * p) a)
        (singularCohomologyChangeCoefficients R X (2 * q) b) := by
  let hd := (Nat.mul_add 2 p q).symm
  have hl := congrArg (singularCohomologyChangeCoefficients R X (2 * (p + q)))
    (singularCohomologyEvenCup_apply ℤ X p q a b)
  have hr := singularCohomologyEvenCup_apply R X p q
    (singularCohomologyChangeCoefficients R X (2 * p) a)
    (singularCohomologyChangeCoefficients R X (2 * q) b)
  have hcup := singularCohomologyChangeCoefficients_cup R X (2 * p) (2 * q) a b
  exact hl.trans ((coefficientChange_degreeTransport R X _ _ hd _).trans
    ((congrArg (eqToIso (congrArg (singularCohomology R X) hd)).hom hcup).trans hr.symm))

/-- Normalized coefficient change preserves every original degree-two cup power. -/
theorem singularCohomologyChangeCoefficients_degreeTwoPow (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (t : singularCohomology ℤ X 2) (n : ℕ) :
    singularCohomologyChangeCoefficients R X (2 * n)
        (singularCohomologyDegreeTwoPow ℤ X t n) =
      singularCohomologyDegreeTwoPow R X (singularCohomologyChangeCoefficients R X 2 t) n := by
  induction n with
  | zero => exact singularCohomologyChangeCoefficients_one R X
  | succ n ih =>
    let hd := congrArg (2 * ·) (Nat.add_comm 1 n)
    let w := singularCohomologyDegreeTwoPow ℤ X t n
    let t' := singularCohomologyChangeCoefficients R X 2 t
    have hcup := (coefficientChange_evenCup R X 1 n t w).trans
      (congrArg (singularCohomologyEvenCup R X 1 n t') ih)
    exact (coefficientChange_degreeTransport R X _ _ hd
      (singularCohomologyEvenCup ℤ X 1 n t w)).trans
      (congrArg (eqToIso (congrArg (singularCohomology R X) hd)).hom hcup)

end AtiyahSinger
