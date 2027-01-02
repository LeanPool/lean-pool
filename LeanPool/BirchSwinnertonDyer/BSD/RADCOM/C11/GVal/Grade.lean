/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MatrixMeasurable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Grade labels and their moment conditions -/

public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- A probability law of grade values with symmetric, mean-zero components and prescribed
determinant and mixed moments. -/
structure GradeLabel (β : ℝ) (S : Finset TBin) (μ : Measure GVal) : Prop where
  prob : IsProbabilityMeasure μ
  g_symm : ∀ᵐ x ∂μ, x.g.IsSymm
  t_symm : ∀ᵐ x ∂μ, x.t.IsSymm
  t_mem : ∀ᵐ x ∂μ, x.t ∈ S
  g_memLp : MemLp GVal.g 2 μ
  mean_g : ∫ x, x.g ∂μ = 0
  mean_t : ∫ x, realM x.t ∂μ = 0
  det : ∫ x, (realM x.t).det ∂μ = 0
  mixed u v : ∫ x, quadM x.g u * quadM (realM x.t) v ∂μ = β⁻¹ * (u ⬝ᵥ v)^2

end OAI.NumberTheory.BSD.RADCOM.C11
