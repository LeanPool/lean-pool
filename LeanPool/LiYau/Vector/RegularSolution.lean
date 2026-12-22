/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.RegularKernel
public import LeanPool.LiYau.Vector.WeakConverse

/-! # Pointwise Li–Yau for the smooth representative of a positive weak solution -/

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
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable [I.Boundaryless]
include B

variable {T : ℝ} {u w : ℝ → X → ℝ}

omit [I.Boundaryless] in
theorem WeakRegular.solution (q : WeakRegular μ V) (j : 0 < T)
    (u' : (form μ V).PositiveWeak T u) (l : (hV).SolutionLY dV T M 0 δ u w) :
    Caloric V A w (Ioo 0 T ×ˢ univ) ∧ ∀ t ∈ Ioo 0 T, ∀ x, LogBound V w t x δ M := by
  obtain ⟨f,r,c⟩ := q _ j _ u'.1
  have b : ContinuousOn w.uncurry (Ioo 0 T ×ˢ univ) := by
    simpa only [iteratedDeriv_zero,Function.uncurry_def] using l.2.2.1 0
  have a : ContinuousOn f.uncurry (Ioo 0 T ×ˢ univ) := fun z hz =>
    (c z.1 hz.1 z.2).self_of_nhds.continuousAt.continuousWithinAt
  have e : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → w s =ᵐ[μ] f s := by
    filter_upwards [l.1,r] with s h k i
    exact (h i).trans (k i).symm
  have d : Caloric V A w (Ioo 0 T ×ˢ univ) := by
    apply (caloric_iff B isOpen_Ioo isOpen_univ).mpr
    constructor
    · constructor
      · classical
        convert b.measurable_piecewise (continuousOn_const (c:=(0:ℝ)))
          (isOpen_Ioo.prod isOpen_univ).measurableSet using 1
        ext z
        by_cases i : z ∈ Ioo 0 T ×ˢ (univ : Set X) <;> simp [Set.piecewise,i,Function.uncurry]
      intro J k o i U m n p
      obtain ⟨g,⟨h,z⟩,s⟩ := u'.1.2 J k o i U m n p
      refine ⟨g,⟨h,?_⟩,s⟩
      filter_upwards [l.1,z] with y hy hz t
      filter_upwards [hy (i t),hz t] with x hx hw g
      exact (hw g).trans hx.symm
    intro t ht x _
    have y : w.uncurry =ᶠ[𝓝 (t,x)] f.uncurry := by
      filter_upwards [(continuous_fst.tendsto (t,x)).eventually (isOpen_Ioo.mem_nhds ht)]
        with z hz
      exact congrFun (agree isOpen_Ioo a b e hz) z.2
    filter_upwards [c _ ht x,y.eventuallyEq_nhds] with z hz he
    exact hz.congr_of_eventuallyEq he
  refine ⟨d,fun _ i x => d.of_version B (w:=w) ?_ i x⟩
  exact ⟨Eventually.of_forall fun _ _ => EventuallyEq.rfl,l.2⟩

end VectorForm
end
end LiYau
