/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Evolve
public import LeanPool.LiYau.Symbol.Equation

/-! # Evolving compact smooth data commutes with the divergence operator -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open Curvature
variable {p : ℝ → X → X → ℝ} (K : (A.dirichlet s).Kernel p) {t : ℝ}
include K

theorem evolve_time (c : CMDiff ∞ f) (k : HasCompactSupport f) (j : 0 < t) :
    timeD (evolve μ p f) t = evolve μ p (A.operator s f) t := by
  obtain ⟨a,v,e,r,h⟩ := A.generator s c k
  funext x
  have b := (A.dirichlet s).operator_symm h (K.rowD_operator 0 j x)
  rw [K.rowD_zero,inner_neg_left,inner_neg_right,neg_inj] at b
  unfold timeD evolve
  rw [(K.pair_derivative j x e).deriv,K.pair_eq j x r,K.j_formRow _ j,b]

theorem evolve_equation [I.Boundaryless] (q : SmoothKernel I p)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) (j : 0 < t) :
    timeD (evolve μ p f) t = A.operator s (evolve μ p f t) := by
  have d := evolve_smooth (μ:=μ) q c.continuous k
  apply pointwise_operator s (d.slice j) (d.time.slice j).continuous
  rw [evolve_time s K c k j]
  obtain ⟨a,v,e,r,h⟩ := A.generator s c k
  have u := (A.dirichlet s).heat_hasOperator h j.le
  rw [show (A.dirichlet s).heat t (-v) = -(A.dirichlet s).heat t v from
    map_neg ((A.dirichlet s).heatMap t) v] at u
  obtain ⟨b,y,z⟩ := u
  refine ⟨b,(A.dirichlet s).heat t v,?_,?_,b,rfl,z⟩
  · rw [y]
    exact (K.heat_version j _).trans (Eventually.of_forall fun x => (K.pair_eq j x e).symm)
  exact (K.heat_version j _).trans (Eventually.of_forall fun x => (K.pair_eq j x r).symm)

end DiffusionSymbol
end
end LiYau
