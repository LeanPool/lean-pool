/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdNaturality

/-! # Uniform control of the adjoint representation modulo its centre -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
omit [Fintype ι]
local notation "T" => tangentSpaceCastModel I (1:X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]
  [IsTopologicalGroup X] [IsIsometricSMul X X] [ProperSpace X]

theorem polynomial_quotient (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [LieGroup I ∞ X] (p : PolynomialGrowth μ 1) :
    ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧ ∀ x : X,
      ‖(adjointDerivative I X).comp (Ad I x)‖ ≤ C * (1 + dist x 1)^d := by
  let b := Module.finBasis ℝ E
  obtain ⟨K,k,B⟩ := b.exists_opNorm_le (F:=E →L[ℝ] E)
  choose C d hC hd h using fun i => polynomial_bracket p
    ((tangentSpaceCastModel I (1:X)).symm (b i))
  let M := 1 + ∑ i, C i
  have m : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hC i).le)
  refine ⟨K*M,∑ i, d i,mul_pos k m,Finset.sum_nonneg fun i _ => hd i,fun x => ?_⟩
  rw [mul_assoc]
  apply B (by positivity)
  intro i
  rw [ContinuousLinearMap.comp_apply,adjoint_natural]
  refine (h i x).trans (mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le
    (by simp) (Finset.single_le_sum (f:=d) (fun i _ => hd i) (Finset.mem_univ i)))
    (by positivity) m.le)
  exact (Finset.single_le_sum (f:=C) (fun i _ => (hC i).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

end Horizontal
end
end LiYau
