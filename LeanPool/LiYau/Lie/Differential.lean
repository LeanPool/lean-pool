/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Horizontal

/-! # Locality and the polarized energy test for a left invariant frame -/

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

omit [LieGroup I ∞ X] in
theorem horizontal_congr (v : GroupLieAlgebra I X) (e : f =ᶠ[𝓝 x] g) :
    horizontal v f x = horizontal v g x := by
  unfold horizontal mvfderiv
  rw [e.mfderiv_eq]
  rfl

omit [LieGroup I ∞ X] in
theorem horizontalPair_support (V : ι → GroupLieAlgebra I X) (g : X → ℝ)
    (k : HasCompactSupport f) : HasCompactSupport (horizontalPair V f g) := by
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x hx
  by_contra H
  have i : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp H
  apply hx
  unfold horizontalPair
  apply Finset.sum_eq_zero
  intro j _
  rw [horizontal_congr _ i]
  simp [horizontal,mvfderiv_zero]

omit [LieGroup I ∞ X] in
theorem horizontalPair_test (V : ι → GroupLieAlgebra I X) (a : CMDiff ∞ f)
    (b : CMDiff ∞ g) (x : X) :
    g x * horizontalPair V f f x =
      horizontalPair V f (f*g) x - 2⁻¹ * horizontalPair V (f*f) g x := by
  unfold horizontalPair
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [horizontal_mul _ a b,horizontal_mul _ a a]
  ring

end
end LiYau
