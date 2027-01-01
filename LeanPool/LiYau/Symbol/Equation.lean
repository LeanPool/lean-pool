/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Laplacian
public import LeanPool.LiYau.Vector.KernelEquation

/-! # The classical heat equation at every point of each smooth kernel row -/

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
open FormData.IsDirichlet.HorizontalForm (smooth_bump)

theorem pointwise_operator (c : CMDiff ∞ f) (j : Continuous g)
    (l : (A.form μ).Laplacian f g) : g = A.operator s f := by
  have := s.full
  ext x
  obtain ⟨φ,U,q,k,o,m,n⟩ := smooth_bump I (isCompact_singleton (x:=x))
  have e : EqOn f (φ*f) U := fun y hy => by
    rw [Pi.mul_apply,show φ y = 1 from n hy,one_mul]
  have z := (A.dirichlet s).laplacian_eqOn o l (A.generator s (q.mul c) k.mul_right) e
  have i := m (mem_singleton x)
  rw [A.op_congr s c (q.mul c) (e.eventuallyEq_of_mem (o.mem_nhds i))]
  exact Measure.eqOn_of_ae_eq z j.continuousOn (A.op_smooth s (q.mul c)).continuous.continuousOn
    (by rw [o.interior_eq]; exact subset_closure) i

theorem kernel_equation {p : ℝ → X → X → ℝ} (K : (A.dirichlet s).Kernel p)
    (q : SmoothRows I p) (x : X) {t : ℝ} (j : 0 < t) :
    dt (fun s => p s x) t = A.operator s (p t x) := by
  apply pointwise_operator s (f:=p t x) (fun y => (q x _ j y).space)
  · exact (show CMDiff ∞ (dt (fun s => p s x) t) from
      fun y => (q x _ j y).dt.space).continuous
  exact FormData.IsDirichlet.Kernel.laplacian_deriv (A.dirichlet s) K j x

end DiffusionSymbol
end
end LiYau
