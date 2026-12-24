/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTorusSyndrome
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Prime.Lemmas

/-! # Cubic Syndrome Polynomial -/

@[expose] public section

namespace U1.Chi
open MvPolynomial
noncomputable section

/-- Three-variable polynomial representation of a reflected compatible syndrome
after one common translation puts all exponents in the nonnegative octant. -/
abbrev CubicPoly :=
  MvPolynomial CubicPrime F₂

/-- First reflected check symbol after inverting the three lattice coordinates. -/
def cubicF : CubicPoly :=
  1 + X .x + X .y

/-- Second side of the exact compatibility equations in reflected coordinates. -/
def cubicG : CubicPoly :=
  1 + X .x * X .y + X .z

/-- Characteristic-two translation in Y, which exchanges Y with the first check symbol. -/
def cubicTranslateYImage : CubicPrime → CubicPoly
  | .x => X .x
  | .y => X .y + X .x + 1
  | .z => X .z

/-- The polynomial algebra map sending `Y` to `Y + X + 1` and fixing the other variables. -/
def cubicTranslateYHom : CubicPoly →ₐ[F₂] CubicPoly :=
  aeval cubicTranslateYImage

theorem cubicTranslateY_involutive : Function.Involutive cubicTranslateYHom :=
  by
  have h₀ : (2 : CubicPoly) = 0 := CharP.cast_eq_zero _ 2
  have h : cubicTranslateYHom.comp cubicTranslateYHom = AlgHom.id F₂ CubicPoly :=
    by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · simp [cubicTranslateYHom, cubicTranslateYImage]
    · simp only [AlgHom.comp_apply, cubicTranslateYHom, MvPolynomial.aeval_X,
        cubicTranslateYImage, map_add, map_one, AlgHom.id_apply]
      linear_combination ((X CubicPrime.x : CubicPoly) + (1 : CubicPoly)) * h₀
    · simp [cubicTranslateYHom, cubicTranslateYImage]
  intro p
  exact congrArg (fun f : CubicPoly →ₐ[F₂] CubicPoly => f p) h

/-- The involutive polynomial algebra equivalence induced by translation in `Y`. -/
def cubicTranslateY : CubicPoly ≃ₐ[F₂] CubicPoly :=
  AlgEquiv.ofAlgHom cubicTranslateYHom cubicTranslateYHom
    (by apply AlgHom.ext; intro p; exact cubicTranslateY_involutive p)
    (by apply AlgHom.ext; intro p; exact cubicTranslateY_involutive p)

theorem cubicF_prime : Prime cubicF :=
  by
  have hx : Prime (X CubicPrime.y : CubicPoly) := MvPolynomial.prime_X
  have hmap : cubicTranslateY (X .y) = cubicF :=
    by
    simp only [cubicTranslateY, AlgEquiv.ofAlgHom_apply, cubicTranslateYHom, aeval_X,
      cubicTranslateYImage, cubicF]
    ring
  rw [← hmap]
  exact (MulEquiv.prime_iff cubicTranslateY).mpr hx

/-- Test divisibility by the first check via substitution Y=1+X, Z=0. -/
def cubicCheckSubstitution : CubicPoly →ₐ[F₂] BinaryPoly :=
  aeval
    (fun i =>
      match i with
      | .x => Polynomial.X
      | .y => 1 + Polynomial.X
      | .z => 0)

theorem cubicF_not_dvd_G : ¬cubicF ∣ cubicG :=
  by
  have h₁ : cubicCheckSubstitution cubicF = 0 :=
    by
    simp only [cubicCheckSubstitution, cubicF, map_add, map_one, aeval_X]
    linear_combination (1 + (Polynomial.X : BinaryPoly)) * (CharP.cast_eq_zero BinaryPoly 2)
  have h₂ : cubicCheckSubstitution cubicG = primePoly .z :=
    by
    simp only [cubicCheckSubstitution, cubicG, map_add, map_mul, map_one, aeval_X, primePoly]
    ring
  intro hd
  have hz := map_dvd cubicCheckSubstitution.toRingHom hd
  change cubicCheckSubstitution cubicF ∣ cubicCheckSubstitution cubicG at hz
  rw [h₁, h₂, zero_dvd_iff] at hz
  exact (primePoly_irreducible .z).ne_zero hz

/-- A finite compatible pair in the polynomial octant has one and only one common
filling. The reflected check symbols are the two actual Hamiltonian checks. -/
theorem cubicSyndrome_polynomial_unique_filling (A B : CubicPoly)
    (h : cubicG * A = cubicF * B) : ∃! q : CubicPoly, A = cubicF * q ∧ B = cubicG * q :=
  by
  have hd : cubicF ∣ cubicG * A := ⟨B, h⟩
  have ha : cubicF ∣ A := (cubicF_prime.dvd_or_dvd hd).resolve_left cubicF_not_dvd_G
  obtain ⟨q, hq⟩ := ha
  have hb : B = cubicG * q :=
    by
    apply mul_left_cancel₀ cubicF_prime.ne_zero
    rw [← h, hq]
    ring
  refine ⟨q, ⟨hq, hb⟩, ?_⟩
  intro q' hq'
  exact mul_left_cancel₀ cubicF_prime.ne_zero (hq'.1.symm.trans hq)

end
end U1.Chi
