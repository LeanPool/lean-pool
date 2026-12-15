/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149AlgebraicSingleton

/-! Algebraic control specialization for an actual finite Boolean rational
polynomial graph. This connects the same polynomial syntax used by the C149
matrix encoder to the algebraic-singleton theorem. -/

@[expose] public section


noncomputable section
open Polynomial

namespace C149.PolynomialScalarSpecialization
open C149.RealPolynomialMatrixEncoding C149.AlgebraicSingleton

variable {P K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℝ]
  [IsScalarTower ℚ K ℝ]

/-- Substitute the parameters in `K` and retain the scalar coordinate as a variable. -/
def specialize (a : P → K) : RealPolynomialMatrixEncoding.Poly (P ⊕ Unit) →+* K[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ K))
    (Sum.elim (fun i => Polynomial.C (a i)) (fun _ => Polynomial.X))

/-- Combine the real embeddings of the parameters with the scalar coordinate `y`. -/
def environment (a : P → K) (y : ℝ) : P ⊕ Unit → ℝ :=
  Sum.elim (fun i => algebraMap K ℝ (a i)) (fun _ => y)

omit [IsScalarTower ℚ K ℝ] in
theorem eval_specialize (a : P → K) (y : ℝ)
    (p : RealPolynomialMatrixEncoding.Poly (P ⊕ Unit)) :
    aeval y (specialize a p)=peval (environment a y) p := by
  have hh : (Polynomial.aeval y).toRingHom.comp (specialize a)=
      peval (environment a y) := by
    ext i
    · simp [specialize,peval,environment]
    · cases i <;> simp [specialize,peval,environment]
  exact congrArg (fun h => h p) hh

/-- Specialize a rational polynomial formula to a univariate sign formula over `K`. -/
def scalarFormula (a : P → K) : Formula (P ⊕ Unit) → SignFormula K
  | .truth => .truth
  | .eq p q => .eqZero (specialize a (p-q))
  | .le p q => .nonneg (specialize a (q-p))
  | .lt p q => .positive (specialize a (q-p))
  | .neg p => .neg (scalarFormula a p)
  | .conj p q => .conj (scalarFormula a p) (scalarFormula a q)
  | .disj p q => .disj (scalarFormula a p) (scalarFormula a q)

omit [IsScalarTower ℚ K ℝ] in
@[simp] theorem holds_scalarFormula (a : P → K) (y : ℝ) (f : Formula (P ⊕ Unit)) :
    (scalarFormula a f).Holds y ↔ f.Holds (environment a y) := by
  induction f with
  | truth => rfl
  | eq p q => simp [scalarFormula,SignFormula.Holds,Formula.Holds,eval_specialize,sub_eq_zero]
  | le p q => simp [scalarFormula,SignFormula.Holds,Formula.Holds,eval_specialize,sub_nonneg]
  | lt p q => simp [scalarFormula,SignFormula.Holds,Formula.Holds,eval_specialize,sub_pos]
  | neg f ih => exact not_congr ih
  | conj f g ihf ihg => exact and_congr ihf ihg
  | disj f g ihf ihg => exact or_congr ihf ihg

/-- For algebraic controls, any uniquely specified scalar section of an
actual rational-polynomial Boolean graph has algebraic value. -/
theorem algebraic_value_of_unique_polynomial_section [Algebra.IsAlgebraic ℚ K]
    (a : P → K) (f : Formula (P ⊕ Unit)) (x : ℝ)
    (hx : f.Holds (environment a x))
    (hunique : ∀ y, f.Holds (environment a y) → y = x) : IsAlgebraic ℚ x := by
  apply isAlgebraic_rat_of_unique_signFormula (scalarFormula a f) x
  · exact (holds_scalarFormula a x f).mpr hx
  · intro y hy
    exact hunique y ((holds_scalarFormula a y f).mp hy)

end C149.PolynomialScalarSpecialization
