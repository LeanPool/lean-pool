/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedPolynomialSubstitution
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.RankPolynomialFactorization

/-! # Affine pullback for univariate filtered groups

The indexing variable is rational. This lets us undo the restriction of
a polynomial factorization to a progression as an exact group identity. -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators TensorProduct

namespace Chowla.StepDrop

/-- Constant weight one for the polynomial variable. -/
abbrev wt : Unit → ℕ := fun _ => 1

/-- Affine substitution polynomial with constant term `a` and slope `b`. -/
def lin (a b : ℚ) (_ : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X ()

theorem lin_weight (a b : ℚ) (i : Unit) : lin a b i ∈ weightedSupportLE wt (wt i) :=
  Submodule.add_mem _ (weightedSupportLE_C _ _ _)
    (weightedSupportLE_mul (weightedSupportLE_C _ 0 _) (weightedSupportLE_X _ ()))

theorem lin_comp (a b c d : ℚ) (i : Unit) :
    MvPolynomial.aeval (R := ℚ) (lin c d) (lin a b i) = lin (a + b * c) (b * d) i := by
  simp only [lin, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change MvPolynomial.C a + MvPolynomial.C b *
    (MvPolynomial.C c + MvPolynomial.C d * MvPolynomial.X ()) = _
  ring

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}

/-- Group of adapted polynomials for the one-variable filtration. -/
abbrev PolyGroup (F : NilpotentLieFiltration M s) :=
  (F.adaptedPolynomialFiltration wt).Group

variable (F : NilpotentLieFiltration M s)

/-- Pull back the polynomial orbit along an affine substitution and take its coordinates. -/
def pull (a b : ℚ) : PolyGroup F →* PolyGroup F :=
  (F.polynomialOrbitCoordinates wt).toMonoidHom.comp
    ((F.polynomialOrbitSubstitute (w := wt) (v := wt) (lin a b) (lin_weight a b)).comp
      (F.polynomialOrbitCoordinates wt).symm.toMonoidHom)

@[simp] theorem pull_log (a b : ℚ) (p : PolyGroup F) :
    ((pull F a b p).coord : VectorPolynomial Unit ℚ M) =
      substitute (lin a b) (p.coord : VectorPolynomial Unit ℚ M) := rfl

theorem pull_eval (a : ℤ) (q : ℕ) (p : PolyGroup F) (t : ℤ) :
    F.polynomialOrbitEval wt (fun _ => t)
      ((F.polynomialOrbitCoordinates wt).symm (pull F a q p)) =
    F.polynomialOrbitEval wt (fun _ => a + q * t)
      ((F.polynomialOrbitCoordinates wt).symm p) := by
  apply F.polynomialOrbitSubstitute_eval (w := wt) (v := wt) (lin a q) (lin_weight a q)
  intro i
  simp [lin]

theorem pull_comp (a b c d : ℚ) (p : PolyGroup F) :
    pull F c d (pull F a b p) = pull F (a + b * c) (b * d) p := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change substitute (lin c d) (substitute (lin a b) p.coord.val) = _
  rw [substitute_comp]
  simp only [lin_comp]
  rfl

@[simp] theorem pull_zero_one (p : PolyGroup F) : pull F 0 1 p = p := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  have hlin : lin 0 1 = (fun i => MvPolynomial.X i) := by
    ext i : 1
    cases i
    simp [lin]
  change substitute (lin 0 1) p.coord.val = _
  rw [hlin, substitute_X]

theorem pull_inverse (a b : ℚ) (hb : b ≠ 0) (p : PolyGroup F) :
    pull F (-a / b) b⁻¹ (pull F a b p) = p := by
  have ha : a + b * (-a / b) = 0 := by field_simp; ring
  rw [pull_comp, ha, mul_inv_cancel₀ hb, pull_zero_one]

theorem pull_factorization (a b : ℚ) (hb : b ≠ 0)
    (x y z p : PolyGroup F) (h : x * y * z = pull F a b p) :
    pull F (-a / b) b⁻¹ x * pull F (-a / b) b⁻¹ y * pull F (-a / b) b⁻¹ z = p := by
  rw [← map_mul, ← map_mul, h, pull_inverse F a b hb]

theorem pull_mem (a b : ℚ) (p : PolyGroup F) (S : Submodule ℚ M)
    (hp : ∀ α, coefficients (p.coord : VectorPolynomial Unit ℚ M) α ∈ S) :
    ∀ α, coefficients ((pull F a b p).coord : VectorPolynomial Unit ℚ M) α ∈ S := by
  intro α
  rw [pull_log, coefficients_substitute]
  exact S.sum_mem (fun β _ => S.smul_mem _ (hp β))

end Chowla.StepDrop
