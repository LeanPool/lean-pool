/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Generator

/-! # On unimodular groups the divergence correction vanishes -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}

theorem div_zero (μ : Measure X) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (v : GroupLieAlgebra I X) : haarDiv μ v = 0 := by
  obtain ⟨U,o,j,_,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=(1:X))) isOpen_univ (subset_univ _)
  obtain ⟨g,c,r,s,_⟩ := exists_contMDiff_support_eq_eq_one_iff I o isClosed_singleton j
  have l : HasCompactSupport g := by rw [HasCompactSupport,tsupport,s]; exact k
  have n : 0 < ∫ x, g x ∂μ := (integral_pos_iff_support_of_nonneg
    (fun x => (r (mem_range_self x)).1) (c.continuous.integrable_of_hasCompactSupport l)).mpr
    (s.symm ▸ o.measure_pos μ ⟨1,j (mem_singleton _)⟩)
  obtain ⟨L,a,b⟩ := mass_derivative (μ:=μ) c l
  have e : L = 0 := a.unique ((hasFDerivAt_const (∫ y, g y ∂μ) _).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => integral_mul_right_eq_self g _))
  have t := b v
  rw [e,haarDiv_spec μ v c l] at t
  exact neg_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right n.ne')

theorem laplace_eq_sum (μ : Measure X) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (V : ι → GroupLieAlgebra I X) (f : X → ℝ) (x : X) :
    laplace μ V f x = ∑ i, horizontal (V i) (horizontal (V i) f) x := by
  simp only [laplace,div_zero,zero_mul,add_zero]

end Horizontal
end
end LiYau
