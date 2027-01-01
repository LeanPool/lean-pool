/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.ConjugateGrowth
public import LeanPool.LiYau.Lie.GlobalFlow
public import LeanPool.LiYau.Lie.AdODE

/-! # Polynomial growth bounds the conjugates of all infinitesimal adjoint operators -/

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

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The adjoint action as a multiplicative homomorphism into continuous endomorphisms. -/
def adjointHom (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X] [ChartedSpace H X]
    [Group X] [LieGroup I ∞ X] : X →* (E →L[ℝ] E) where
  toFun := Ad I
  map_one' := Ad_one I X
  map_mul' x y := by ext w; exact Ad_mul x y w

theorem Large.Line.ad_exp {γ : ℝ → X} (h : Large.Line v γ) (t : ℝ) :
    Ad I (γ t) = NormedSpace.exp (t • bracketOp v) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have b : Ad I (γ 0) = 1 := by rw [h.1];exact Ad_one I X
  have z := transport_exp (D:=1) (A:=bracketOp v) (B:=bracketOp v)
    (f:=Ad I ∘ γ) convex_univ isOpen_univ (mem_univ _) (mem_univ t)
    (by simp) b (fun t _ => Weighted.derivative_Ad v (h.2 t))
  simpa only [Function.comp_apply,mul_one,one_mul] using z

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]
  [IsTopologicalGroup X] [IsIsometricSMul X X] [ProperSpace X]

theorem polynomial_bracket (p : PolynomialGrowth μ 1) (v : GroupLieAlgebra I X) :
    ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧ ∀ x : X,
      ‖Ad I x * bracketOp v * Ad I x⁻¹‖ ≤ C * (1 + dist x 1)^d := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨γ,h⟩ := Large.line_exists v
  exact p.conjugate (adjointHom I X) (smooth_Ad I).continuous γ
    (continuous_iff_continuousAt.mpr fun t => (h.regular t).continuousAt) _ h.ad_exp

end Horizontal
end
end LiYau
