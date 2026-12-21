/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import LeanPool.LiYau.Vector.Combination
public import LeanPool.LiYau.Symbol.Operator

/-! # The smooth diffusion symbol of a finite system of fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}

/-- Evaluation of a tangent covector at a fixed tangent vector. -/
def evaluateCovector (x : X) (v : TangentSpace I x) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  show (E →L[ℝ] ℝ) →L[ℝ] ℝ from
    ContinuousLinearMap.apply ℝ ℝ (show E from v)

/-- The covector-to-vector map given by the sum of the rank-one field maps. -/
def squareMap (V : ι → Field I X) (x : X) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  ∑ i, (evaluateCovector x ((V i).val x)).smulRight ((V i).val x)

theorem squareMap_apply (V : ι → Field I X) (x : X) (l : TangentSpace I x →L[ℝ] ℝ) :
    squareMap V x l = ∑ i, l ((V i).val x) • (V i).val x := by
  rw [squareMap, sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- The diffusion symbol of the horizontal sum of squares. -/
def squares (V : ι → Field I X) : DiffusionSymbol I X where
  map := squareMap V
  symm := by
    intro x l m
    simp [squareMap_apply,map_sum,mul_comm]
  nonneg := by
    intro x l
    simp only [squareMap_apply,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  smooth := by
    intro f c
    simp_rw [squareMap_apply]
    exact (combine V _ (fun i => smooth (V i) c)).property

theorem squares_pair (V : ι → Field I X) (f g : X → ℝ) :
    (squares V).pair f g = horizontalPair V f g := by
  ext x
  simp [DiffusionSymbol.pair,squares,squareMap_apply,map_sum,horizontalPair,horizontal]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

theorem squares_operator (c : CMDiff ∞ f)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i)) :
    (squares V).operator s f = laplace V A f := by
  have := s.locallyFinite
  have : CMDiff ∞ (laplace V A f) := ContMDiff.sum fun i _ =>
    (smooth _ (smooth _ c)).sub ((b i).1.mul (smooth _ c))
  ext x
  rw [← neg_neg (laplace V A f x)]
  apply (squares V).op_local s isOpen_univ (mem_univ x) c this.neg
  intro g d k _
  have t := (adjoint_combine (fun i => (b i).2) (fun i => smooth (V i) c)).2 g d k
  rw [squares_pair]
  simp only [combine_apply,← neg_sub (horizontal _ _ _) (A _ _ * _), Finset.sum_neg_distrib] at t
  exact t

end
end LiYau.VectorForm
