/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Haar.Graded
public import LeanPool.LiYau.Lie.Dilation
public import LeanPool.LiYau.Lie.Growth
public import LeanPool.LiYau.Lie.Unimodular

/-! # The dimension exponent from one graded automorphism of a horizontal Lie group -/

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
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm
variable {κ : Type*} [Fintype κ] {Q : ℕ}

/-- A single smooth automorphism with horizontal weight one and an eigenbasis
of integer weights on the whole Lie algebra. The dimension is the sum of weights. -/
structure Grading (V : ι → GroupLieAlgebra I X) (κ : Type*) [Fintype κ] where
  /-- The group automorphism implementing the grading dilation at factor two. -/
  T : X ≃ₜ* X
  smooth : ContMDiff I I ∞ T
  inverse : ContMDiff I I ∞ T.symm
  first : Scales V T.toMulEquiv 2
  /-- The homogeneous basis of the Lie algebra. -/
  basis : Module.Basis κ ℝ (GroupLieAlgebra I X)
  /-- The positive degree of each basis vector for the grading. -/
  weight : κ → ℕ
  eigen : ∀ i, mfderiv I I T 1 (basis i) =
    ((2:ℝ)^weight i) • mulInvariantVectorField (basis i) (T 1)

namespace Grading
variable (G : Grading V κ)

/-- The homogeneous dimension given by the sum of the basis weights. -/
def dimension : ℕ := ∑ i, G.weight i

omit [Fintype ι] in
theorem volume (μ : Measure X) [μ.IsHaarMeasure] :
    MeasurePreserving G.T (((2 : ENNReal)^G.dimension) • μ) μ := by
  have q := HaarChart.graded G.T G.smooth G.basis G.weight G.eigen
  have e : (mulEquivHaarChar G.T : ENNReal) = 2^G.dimension := by
    rw [← ENNReal.ofReal_coe_nnreal,q,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [dimension]
  refine ⟨G.T.continuous.measurable,?_⟩
  rw [Measure.map_smul,← e]
  · exact mulEquivHaarChar_smul_map μ G.T
  · exact G.T.continuous.measurable.aemeasurable

variable (A : ControlDistance V)
include A

omit [MeasurableSpace X] [BorelSpace X] in
theorem scale (x : X) : dist (G.T x) 1 = 2 * dist x 1 := by
  have b : dist (G.T x) (G.T 1) = 2 * dist x 1 :=
    G.first.distance G.smooth G.inverse (by norm_num) A.metric x 1
  rwa [map_one] at b

theorem doubling (μ : Measure X) [μ.IsHaarMeasure] (r : ℝ) :
    VolumeBound μ r (2^G.dimension) := by
  let : IsIsometricSMul X X := A.isometric
  exact dilation_doubling (G.scale A) (G.volume μ) r

include G in
theorem unimodular (μ : Measure X) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  let : IsIsometricSMul X X := A.isometric
  let : CompleteSpace X := complete_left X
  have m := (identify μ V).intrinsic (dirichlet μ V) A.metric
  exact right_of_doubling ((dirichlet μ V).intrinsic_ball_finite _ m 1)
    (fun r _ => G.doubling A μ r)

theorem estimates (μ : Measure X) [μ.IsHaarMeasure] :
    Estimates μ V (4*dimensionC G.dimension) 0 (dimensionDelta G.dimension) :=
  A.dimension (G.scale A) (G.volume μ)

end Grading
end Horizontal
end
end LiYau
