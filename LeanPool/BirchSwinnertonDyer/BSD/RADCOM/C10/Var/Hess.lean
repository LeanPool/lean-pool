/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Analysis
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The generalized Hessian

Applies to germs on the Hermitian matrices which are C¹ with Lipschitz
gradient near zero. Take an ultralimit of the second derivative along
a generic filter approaching zero through the PD cone. Average over
relabelings for naturality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Hess
open Set Topology Filter MeasureTheory

variable {D : Type} [Finite D]

open scoped Classical in
/-- C¹ with Lipschitz gradient near zero. -/
structure Reg (f : HMat D → ℝ) : Prop where
  diff : ∀ᶠ Z in 𝓝 0, DifferentiableAt ℝ f Z
  lip : ∃ s ∈ 𝓝 0, ∃ C, LipschitzOnWith C (fderiv ℝ f) s

open scoped Classical in
/-- An ultrafilter on matrices that tends to zero through positive definite matrices and avoids Haar
null sets. -/
structure Generic (U : Ultrafilter (HMat D)) : Prop where
  near : (U : Filter (HMat D)) ≤ 𝓝 0
  pd : ∀ᶠ Z in (U : Filter (HMat D)), Z.PosDef
  haar [MeasurableSpace (HMat D)] [BorelSpace (HMat D)]
    (μ : Measure (HMat D)) [μ.IsAddHaarMeasure] : (U : Filter (HMat D)) ≤ ae μ

open scoped Classical in
/-- A chosen generic ultrafilter when one exists, otherwise the principal one at zero. -/
def choice (D : Type) : Ultrafilter (HMat D) :=
  if h : ∃ U : Ultrafilter (HMat D), Generic U then h.choose else pure 0

open scoped Classical in
/-- The limit of the second derivative of `f` along `U`. -/
def along (f : HMat D → ℝ) (U : Ultrafilter (HMat D)) :
    HMat D →L[ℝ] HMat D →L[ℝ] ℝ :=
  limUnder (U : Filter (HMat D)) (fderiv ℝ (fderiv ℝ f))

open scoped Classical in
/-- The chosen ultrafilter on `Fin n` matrices transported to `D` along `e`. -/
def reindex (n : ℕ) (e : D ≃ Fin n) : Ultrafilter (HMat D) :=
  (choice (Fin n)).map (fun Z => Z.select e)

open scoped Classical in
/-- The average over all labellings `D ≃ Fin n` of the generalized Hessian. -/
def mean (f : HMat D → ℝ) (n : ℕ) : HMat D →L[ℝ] HMat D →L[ℝ] ℝ :=
  (Nat.card (D ≃ Fin n) : ℝ)⁻¹ • ∑ᶠ e, along f (reindex n e)

open scoped Classical in
/-- The generalized Hessian, at zero. -/
def atZero (f : HMat D → ℝ) : HMat D →L[ℝ] HMat D →L[ℝ] ℝ :=
  mean f (Nat.card D)

end OAI.NumberTheory.BSD.RADCOM.C10.Hess
