/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness transport for the band transform and its positive spectral parts. -/

public section

open scoped InnerProductSpace ComplexOrder
open Set Metric

namespace C112

/-- If the positive Gram operator is compact, its defining map is compact. -/
theorem isCompactOperator_of_adjoint_comp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (hT : IsCompactOperator (T.adjoint.comp T)) : IsCompactOperator T := by
  classical
  let G := T.adjoint.comp T
  let D : Set E := closedBall 0 1
  have hG : IsCompactOperator G := hT
  have htb : TotallyBounded (G '' D) :=
    (hG.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr ?_
  suffices h : TotallyBounded (T '' D) from h.closure.isCompact_of_isClosed isClosed_closure
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨q, hqD, hqfin, hqcover⟩ :=
    Metric.finite_approx_of_totallyBounded htb (ε ^ 2 / 2) (by positivity)
  have := hqfin.to_subtype
  have hpre (z : q) : ∃ y : E, y ∈ D ∧ G y = (z : E) := hqD z.property
  choose pick hpick hpickEq using hpre
  refine ⟨range (fun z : q ↦ T (pick z)), finite_range _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hgx : G x ∈ G '' D := ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hball⟩ := mem_iUnion₂.mp (hqcover hgx)
  let y := pick ⟨z, hz⟩
  have hy : y ∈ D := hpick _
  have hGy : G y = z := hpickEq _
  have hdist : ‖G (x - y)‖ < ε ^ 2 / 2 := by
    simpa only [mem_ball, dist_eq_norm, map_sub, hGy] using hball
  have hx' : ‖x‖ ≤ 1 := by simpa [D] using hx
  have hy' : ‖y‖ ≤ 1 := by simpa [D] using hy
  have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
  have hnorm : ‖T (x - y)‖ ^ 2 ≤ 2 * ‖G (x - y)‖ := by
    calc
      _ = (⟪G (x - y), x - y⟫_ℂ).re := T.apply_norm_sq_eq_inner_adjoint_left (x - y)
      _ ≤ ‖⟪G (x - y), x - y⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖G (x - y)‖ * ‖x - y‖ := norm_inner_le_norm _ _
      _ ≤ _ := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
  have hsmall : ‖T (x - y)‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hnorm.trans_lt (by linarith))
  refine mem_iUnion₂.mpr ⟨T y, ⟨⟨z, hz⟩, rfl⟩, ?_⟩
  simpa only [mem_ball, dist_eq_norm, map_sub] using hsmall

/-- The continuous-functional-calculus positive part of a compact self-adjoint
operator is compact. Its Gram square is the product of the original operator
and its positive part. -/
theorem isCompactOperator_posPart {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hcompact : IsCompactOperator A) :
    IsCompactOperator (A⁺ : E →L[ℂ] E) := by
  have hP : IsSelfAdjoint A⁺ := .of_nonneg (CFC.posPart_nonneg A)
  apply isCompactOperator_of_adjoint_comp
  rw [hP.adjoint_eq]
  change IsCompactOperator (A⁺ * A⁺ : E →L[ℂ] E)
  have hEq : A * A⁺ = A⁺ * A⁺ := calc
    _ = (A⁺ - A⁻) * A⁺ := by rw [CFC.posPart_sub_negPart A hA]
    _ = _ := by rw [sub_mul, CFC.negPart_mul_posPart, sub_zero]
  rw [← hEq]
  exact hcompact.comp_clm A⁺

end C112

end
