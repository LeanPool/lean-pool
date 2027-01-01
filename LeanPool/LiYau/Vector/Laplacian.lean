/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Local
public import LeanPool.LiYau.Form.LaplacianCongr
public import LeanPool.LiYau.Vector.Caloric

/-! # Pointwise identification of a continuous generator on smooth functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
omit [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [Fintype ι] in
include B in
theorem adjointsOf : HasAdjoints μ V := fun i => ⟨_,B i⟩

local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)

include B in
omit [BorelSpace X] [SigmaFinite μ] [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E]
    [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] in
theorem laplace_continuous (c : CMDiff ∞ f) : Continuous (laplace V A f) := by
  apply continuous_finsetSum
  intro i _
  exact (smooth _ (smooth _ c)).continuous.sub
    ((B i).1.mul (smooth _ c).continuous)

include B in
omit [SigmaFinite μ] in
theorem laplacian_pointwise (c : CMDiff ∞ f) (j : Continuous g)
    (l : (form μ V).Laplacian f g) : g = laplace V A f := by
  ext x
  obtain ⟨φ,U,q,k,o,m,n⟩ := smooth_bump I (isCompact_singleton (x:=x))
  have e : EqOn f (φ*f) U := fun y hy => by
    rw [Pi.mul_apply,show φ y = 1 from n hy,one_mul]
  have z := (hV).laplacian_eqOn o l (generator V A B (q.mul c) k.mul_right) e
  have i := m (mem_singleton x)
  rw [laplace_congr V A (show f =ᶠ[𝓝 x] φ*f from
    Filter.mem_of_superset (o.mem_nhds i) (fun _ hw => e hw))]
  exact Measure.eqOn_of_ae_eq z j.continuousOn (laplace_continuous B (q.mul c)).continuousOn
    (by rw [o.interior_eq]; exact subset_closure) i

end VectorForm
end
end LiYau
