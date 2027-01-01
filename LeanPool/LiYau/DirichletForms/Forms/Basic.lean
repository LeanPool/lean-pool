/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Nonnegative symmetric forms

A form on a specified linear subspace, using mathlib's bilinear forms.
No continuity or density assumption is imposed at this stage.
-/

@[expose] public section

namespace DirichletForms

/-- A nonnegative symmetric bilinear form with a specified domain. -/
structure SymmetricForm (H : Type*) [AddCommGroup H] [Module ℝ H] where
  /-- The linear subspace on which the bilinear energy is defined. -/
  domain : Submodule ℝ H
  /-- The symmetric bilinear energy on the form domain. -/
  form : LinearMap.BilinForm ℝ domain
  posSemidef : form.IsPosSemidef

namespace SymmetricForm

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The diagonal energy of a form. -/
def energy (E : SymmetricForm H) (u : E.domain) : ℝ :=
  E.form u u

/-- Energy is nonnegative, by the existing mathlib predicate. -/
theorem energy_nonneg (E : SymmetricForm H) (u : E.domain) :
    0 ≤ E.energy u :=
  E.posSemidef.nonneg u

/-- Cauchy–Schwarz, obtained directly from mathlib. -/
theorem cauchy_schwarz (E : SymmetricForm H) (u v : E.domain) :
    (E.form u v) ^ 2 ≤ E.energy u * E.energy v :=
  E.form.apply_sq_le_of_symm E.posSemidef.nonneg
    (by
      constructor
      exact E.posSemidef.eq) u v

end SymmetricForm

end DirichletForms
