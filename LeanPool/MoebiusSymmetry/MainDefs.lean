/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.SphereActions
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The sharp `4n` bound: definitions

Definitions for the main result stated in `MainTheorem.lean`, which follows Theorem 4, Remark 7,
and Theorem 8 of `paper/moebius_symmetry_bound.tex`. The sphere maps use the general Möbius action
and complex conjugation.

The Riemann sphere is `OnePoint ℂ`, with Mathlib's action of `GL₂(ℂ)` by Möbius maps. A curve of
bidegree `(n, n)` in `P¹ × P¹` is given by its affine equation `P ∈ ℂ[X, Y]`, where `X` is `X 0` and
`Y` is `X 1`. The real structure is `τ(x, y) = (ȳ, x̄)`; its fixed points `(z, z̄)` form the sphere.
-/

@[expose] public section

namespace MoebiusSymmetry.Main

open MvPolynomial Matrix

/-- The Möbius map `z ↦ (a z + b) / (c z + d)` of the matrix `g = !![a, b; c, d]`, as a permutation
of the Riemann sphere. -/
noncomputable def mobius (g : GL (Fin 2) ℂ) : Equiv.Perm (OnePoint ℂ) :=
  MulAction.toPermHom (GL (Fin 2) ℂ) (OnePoint ℂ) g

/-- Complex conjugation `z ↦ z̄` on the Riemann sphere, fixing `∞`. -/
noncomputable def conj : Equiv.Perm (OnePoint ℂ) :=
  sphereConjPerm

/-- The anti-Möbius map `z ↦ (a z̄ + b) / (c z̄ + d)` of the matrix `g = !![a, b; c, d]`. -/
noncomputable def antiMobius (g : GL (Fin 2) ℂ) : Equiv.Perm (OnePoint ℂ) :=
  mobius g * conj

/-- Denominator-cleared substitution with separate bounds on the two degrees of `P`. -/
noncomputable def substitute₂ (a b : ℕ) (g : GL (Fin 2) ℂ) (U V P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ s ∈ P.support, C (P.coeff s) *
    ((C (g 0 0) * U + C (g 0 1)) ^ s 0 * (C (g 1 0) * U + C (g 1 1)) ^ (a - s 0)) *
    ((C (star (g 0 0)) * V + C (star (g 0 1))) ^ s 1 *
      (C (star (g 1 0)) * V + C (star (g 1 1))) ^ (b - s 1))

/-- `P((a U + b) / (c U + d), (ā V + b̄) / (c̄ V + d̄)) · (c U + d)ⁿ (c̄ V + d̄)ⁿ`, with
denominators cleared, for `P` of bidegree at most `(n, n)` and `g = !![a, b; c, d]`. -/
noncomputable def substitute (n : ℕ) (g : GL (Fin 2) ℂ) (U V P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  substitute₂ n n g U V P

/-- Pullback by a Möbius map using separate bounds on the two degrees. -/
noncomputable def pullback₂ (a b : ℕ) (g : GL (Fin 2) ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  substitute₂ a b g (X 0) (X 1) P

/-- The equation of the preimage of the curve `P = 0` under the action `(x, y) ↦ (g x, ḡ y)` of
the Möbius map of `g` on `P¹ × P¹`. -/
noncomputable def pullback (n : ℕ) (g : GL (Fin 2) ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  substitute n g (X 0) (X 1) P

/-- The equation of the preimage of the curve `P = 0` under the action `(x, y) ↦ (g y, ḡ x)` of
the anti-Möbius map `z ↦ g(z̄)` on `P¹ × P¹`. -/
noncomputable def antiPullback (n : ℕ) (g : GL (Fin 2) ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  substitute n g (X 1) (X 0) P

/-- `P† = ∑ conj(p_ij) X^j Y^i`, the equation of the image of the curve under `τ`. -/
noncomputable def dagger (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  rename (Equiv.swap (0 : Fin 2) 1) (map (starRingEnd ℂ) P)

/-- `P` is the affine equation of an irreducible curve of bidegree `(n, n)`, `n ≥ 2`, that is real
for `τ`. -/
structure IsRealCurve (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Prop where
  two_le : 2 ≤ n
  degreeOf_X : P.degreeOf 0 = n
  degreeOf_Y : P.degreeOf 1 = n
  irreducible : Irreducible P
  real : ∃ lam : ℂ, lam ≠ 0 ∧ dagger P = C lam * P

/-- The real points of the curve in the finite chart: the `z` with `P(z, z̄) = 0`. -/
def realPoints (P : MvPolynomial (Fin 2) ℂ) : Set ℂ :=
  {z | eval ![z, star z] P = 0}

/-- `f ∈ G_C`: `f` is a Möbius or anti-Möbius map whose action on `P¹ × P¹` preserves the curve
`P = 0` of bidegree `(n, n)`, that is, sends its equation to a nonzero multiple of itself. -/
def IsSymmetry (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) (f : Equiv.Perm (OnePoint ℂ)) : Prop :=
  (∃ g : GL (Fin 2) ℂ, f = mobius g ∧ ∃ μ : ℂ, μ ≠ 0 ∧ pullback n g P = C μ * P) ∨
  (∃ g : GL (Fin 2) ℂ, f = antiMobius g ∧ ∃ μ : ℂ, μ ≠ 0 ∧ antiPullback n g P = C μ * P)

/-- The holomorphic part `H = F ∩ Möb` of a group of permutations of the sphere. -/
noncomputable def holomorphicPart (F : Subgroup (Equiv.Perm (OnePoint ℂ))) :
    Subgroup (Equiv.Perm (OnePoint ℂ)) :=
  F ⊓ (MulAction.toPermHom (GL (Fin 2) ℂ) (OnePoint ℂ)).range

end MoebiusSymmetry.Main
