/-
Copyright (c) 2021 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen, María Inés de Frutos-Fernández, Filippo A. E. Nuccio
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic

/-!
Private C179 adaptation of Mathlib/FieldTheory/RatFunc/AsPolynomial.lean at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Unrelated imports and declarations
were removed; retained declaration bodies are unchanged.
-/

@[expose] public section

noncomputable section

universe u

variable {K : Type u}

namespace RatFunc

section Eval

open scoped nonZeroDivisors Polynomial

open RatFunc

/-! ### Polynomial structure: `C`, `X`, `eval` -/

section Domain

variable [CommRing K] [IsDomain K]

/-- `RatFunc.C a` is the constant rational function `a`. -/
def C : K →+* K⟮X⟯ := algebraMap _ _

@[simp]
theorem algebraMap_eq_C : algebraMap K K⟮X⟯ = C :=
  rfl

@[simp]
theorem algebraMap_C (a : K) : algebraMap K[X] K⟮X⟯ (Polynomial.C a) = C a :=
  rfl

@[simp]
theorem algebraMap_comp_C : (algebraMap K[X] K⟮X⟯).comp Polynomial.C = C :=
  rfl


/-- `RatFunc.X` is the polynomial variable (aka indeterminate). -/
def X : K⟮X⟯ :=
  algebraMap K[X] K⟮X⟯ Polynomial.X

@[simp]
theorem algebraMap_X : algebraMap K[X] K⟮X⟯ Polynomial.X = X :=
  rfl

end Domain

section Field

variable [Field K]

@[simp]
theorem num_C (c : K) : num (C c) = Polynomial.C c :=
  num_algebraMap _

@[simp]
theorem denom_C (c : K) : denom (C c) = 1 :=
  denom_algebraMap _

@[simp]
theorem num_X : num (X : K⟮X⟯) = Polynomial.X :=
  num_algebraMap _

@[simp]
theorem denom_X : denom (X : K⟮X⟯) = 1 :=
  denom_algebraMap _

theorem X_ne_zero : (X : K⟮X⟯) ≠ 0 :=
  RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

variable {L : Type u} [Field L]

/-- Evaluate a rational function `p` given a ring hom `f` from the scalar field
to the target and a value `x` for the variable in the target.

Fractions are reduced by clearing common denominators before evaluating:
`eval id 1 ((X^2 - 1) / (X - 1)) = eval id 1 (X + 1) = 2`, not `0 / 0 = 0`.
-/
def eval (f : K →+* L) (a : L) (p : K⟮X⟯) : L :=
  (num p).eval₂ f a / (denom p).eval₂ f a

end Field

end Eval

end RatFunc
