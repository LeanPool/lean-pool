/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import LeanPool.LiYau.Lie.MassDerivative

/-! # Constant divergence of the invariant vector fields for left Haar measure -/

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
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [μ.Regular]
open scoped Pointwise
namespace Horizontal

omit [LieGroup I ∞ X] [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem mass_ratio (I : ModelWithCorners ℝ E H) (μ : Measure X) [μ.IsHaarMeasure]
    (c : Continuous f) (d : Continuous g) (z : E) :
    (∫ x, g x ∂μ) * mass μ I f z = (∫ x, f x ∂μ) * mass μ I g z := by
  let y := (extChartAt I (1:X)).symm z
  have q (φ : X → ℝ) (b : Continuous φ) :
      mass μ I φ z = (Measure.map (· * y) μ).haarScalarFactor μ • (∫ x, φ x ∂μ) := by
    have m : Measurable (· * y) := by fun_prop
    change (∫ x, φ (x*y) ∂μ) = _
    conv_lhs => rw [← integral_map m.aemeasurable b.aestronglyMeasurable,
      Measure.isMulLeftInvariant_eq_smul (Measure.map (· * y) μ) μ,integral_smul_nnreal_measure]
  rw [q _ c,q _ d]
  simp only [NNReal.smul_def,smul_eq_mul]
  ring

theorem divergence (μ : Measure X) [μ.IsHaarMeasure] (v : GroupLieAlgebra I X) :
    ∃ A : ℝ, ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
      (∫ x, horizontal v f x ∂μ) = A * ∫ x, f x ∂μ := by
  obtain ⟨U,o,j,_,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=(1:X))) isOpen_univ (subset_univ _)
  obtain ⟨g,c,r,s,_⟩ := exists_contMDiff_support_eq_eq_one_iff I o isClosed_singleton j
  have l : HasCompactSupport g := by rw [HasCompactSupport,tsupport,s]; exact k
  have n : 0 < ∫ x, g x ∂μ := (integral_pos_iff_support_of_nonneg
    (fun x => (r (mem_range_self x)).1) (c.continuous.integrable_of_hasCompactSupport l)).mpr
    (s.symm ▸ o.measure_pos μ ⟨1,j (mem_singleton _)⟩)
  refine ⟨(∫ x, horizontal v g x ∂μ) / (∫ x, g x ∂μ),?_⟩
  intro f i u
  obtain ⟨L,a,b⟩ := mass_derivative (μ:=μ) i u
  obtain ⟨K,w,y⟩ := mass_derivative (μ:=μ) c l
  have e := (a.const_smul (∫ x, g x ∂μ)).unique
    ((w.const_smul (∫ x, f x ∂μ)).congr_of_eventuallyEq
      (Eventually.of_forall (mass_ratio I μ i.continuous c.continuous)))
  have q := DFunLike.congr_fun e (mvfderiv I (extChartAt I (1:X)) 1 v)
  let u₀ := mvfderiv I (extChartAt I (1:X)) 1 v
  change (∫ x, g x ∂μ) * L u₀ = (∫ x, f x ∂μ) * K u₀ at q
  unfold u₀ at q
  rw [b,y] at q
  field_simp
  linarith

end Horizontal
end
end LiYau
