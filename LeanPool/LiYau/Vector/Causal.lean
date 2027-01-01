/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.MovingInitial

/-! # Heat row extended by zero before the pole -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
variable {T : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
local notation "L" => Ioo (0:ℝ) T
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (I.prod I)
variable {w : ℝ → X → ℝ} {x : X}
local notation "Ω" => Measure.prod (volume : Measure ℝ) μ
include B K

/-- The heat kernel extended by zero at nonpositive times. -/
def causal (p : ℝ → X → X → ℝ) (x : X) (z : ℝ × X) :=
  if 0 < z.1 then p z.1 x z.2 else 0

omit [I.Boundaryless] [μ.IsOpenPosMeasure] in
theorem causal_measurable (x : X) : Measurable (causal p x) := by
  have h : ContinuousOn (fun q : ℝ × X => p q.1 x q.2) (Ioi 0 ×ˢ univ) := by
    simpa using! (K.point_joint 0).comp
      (show ContinuousOn (fun q : ℝ × X => (q.1,x,q.2)) (Ioi 0 ×ˢ univ) from
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn)
      (fun _ i => ⟨i.1,trivial⟩)
  convert h.measurable_piecewise
    (continuousOn_const (c:=(0:ℝ))) (isOpen_Ioi.prod isOpen_univ).measurableSet using 1
  ext z
  simp [causal,Set.piecewise]

omit [I.Boundaryless] in
theorem causal_slice (x : X) (r : ℝ) :
    Integrable (fun y => causal p x (r,y)) μ ∧
    (∫ y, ‖causal p x (r,y)‖ ∂μ) ≤ 1 := by
  by_cases i : 0 < r
  · simp only [causal,ite_eq_left i,Real.norm_eq_abs,abs_of_pos (K.pos _ i x _)]
    exact ⟨K.integrable i x,K.mass_le_one i x⟩
  simp [causal,i]

omit [I.Boundaryless] in
theorem causal_mass (x : X) (a b : ℝ) (i : a ≤ b) :
    IntegrableOn (causal p x) (Icc a b ×ˢ univ) Ω ∧
  (∫ z in Icc a b ×ˢ univ, ‖causal p x z‖ ∂Ω) ≤ b - a := by
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ]
  have m := (causal_measurable B K x).aestronglyMeasurable
    (μ:=((volume : Measure ℝ).restrict (Icc a b)).prod μ)
  have h : Integrable (causal p x) (((volume : Measure ℝ).restrict (Icc a b)).prod μ) := by
    apply (integrable_prod_iff m).mpr
    refine ⟨Eventually.of_forall fun r => (causal_slice B K x r).1,?_⟩
    apply (integrableOn_const (C:=(1:ℝ)) isCompact_Icc.measure_lt_top.ne).mono'
      m.norm.integral_prod_right'
    filter_upwards with r
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (causal_slice B K x r).2
  refine ⟨h,?_⟩
  rw [integral_prod _ h.norm]
  refine (integral_mono h.norm.integral_prod_left
    (integrableOn_const (C:=(1:ℝ)) isCompact_Icc.measure_lt_top.ne)
      (fun r => (causal_slice B K x r).2)).trans ?_
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr i)]

end
end LiYau.VectorForm
