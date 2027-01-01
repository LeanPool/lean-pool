/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Operator.ProductFunctional

/-! # Riesz–Markov representation of the product pairing

The theorem constructs a regular Borel measure representing the operator on
products of compactly supported continuous functions. No kernel is assumed.
Measure-level symmetry, uniqueness and marginal domination are separate
questions, not prerequisites for the cutoff energy argument.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- Chosen positive extension of the product pairing. -/
noncomputable def operatorProductFunctional (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) : C_c(X × X, ℝ) →ₚ[ℝ] ℝ :=
  Classical.choose (exists_productFunctional μ J hJ)

theorem operatorProductFunctional_tensor (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) (f g : C_c(X, ℝ)) :
    operatorProductFunctional μ J hJ (ccTensor f g) =
      inner ℝ (ccToL2 μ f) (J (ccToL2 μ g)) :=
  Classical.choose_spec (exists_productFunctional μ J hJ) f g

/-- Riesz–Markov–Kakutani measure of a sub-Markov operator. -/
noncomputable def operatorMeasure (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) : Measure (X × X) :=
  RealRMK.rieszMeasure (operatorProductFunctional μ J hJ)

instance operatorMeasure_regular (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) : (operatorMeasure μ J hJ).Regular := by
  unfold operatorMeasure
  infer_instance

/-- Integral representation on every compactly supported continuous test. -/
theorem integral_operatorMeasure (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) (h : C_c(X × X, ℝ)) :
    (∫ z, h z ∂operatorMeasure μ J hJ) = operatorProductFunctional μ J hJ h :=
  RealRMK.integral_rieszMeasure _ _

/-- Integral representation of the operator pairing on separated tests. -/
theorem integral_operatorMeasure_tensor (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) (f g : C_c(X, ℝ)) :
    (∫ z : X × X, f z.1 * g z.2 ∂operatorMeasure μ J hJ) =
      inner ℝ (ccToL2 μ f) (J (ccToL2 μ g)) := by
  change (∫ z, ccTensor f g z ∂operatorMeasure μ J hJ) = _
  rw [integral_operatorMeasure, operatorProductFunctional_tensor]

/-- Symmetry on separated compactly supported tests. This is not yet a
statement of equality of the measure and its pushforward under swapping. -/
theorem integral_operatorMeasure_tensor_swap (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J)
    (hJs : ∀ f g, inner ℝ (J f) g = inner ℝ f (J g))
    (f g : C_c(X, ℝ)) :
    (∫ z : X × X, f z.1 * g z.2 ∂operatorMeasure μ J hJ) =
      ∫ z : X × X, g z.1 * f z.2 ∂operatorMeasure μ J hJ := by
  rw [integral_operatorMeasure_tensor μ J hJ f g,
    integral_operatorMeasure_tensor μ J hJ g f]
  rw [← hJs, real_inner_comm (ccToL2 μ g) (J (ccToL2 μ f))]

end DirichletForms
