/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Haar.Average
public import LeanPool.LiYau.Vector.DensityChart

/-! # Left Haar measure has a smooth strictly positive density -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
namespace HaarChart
variable [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph X E}
  {y x : X} {z : E} {ρ : E → ℝ}

variable [IsTopologicalGroup X] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  [ν.IsAddHaarMeasure] {f g : X → ℝ}
variable (a : Frame I e) (k : y ∈ e.source)
include a k
variable [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [μ.IsHaarMeasure]
open scoped Pointwise

open VectorForm

omit [BorelSpace X] [MeasurableSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem Frame.mass (ν : Measure E) [ν.IsAddHaarMeasure] (s : tsupport f ⊆ e.source)
    (l : HasCompactSupport f) (p : Continuous f) (u : 0 ≤ f) (v : f y ≠ 0) :
    0 < ∫ z in e.target, density e y z * f (e.symm z) ∂ν := by
  let G := fun z => density e y z * chartTest e f z
  have b : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases i : z ∈ e.target
    · apply ((a.regular k i).continuousAt.mul (p.continuousAt.comp
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds i)))).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds i] with w h
      simp [G,chartTest,h]
    have j := mt (@(chart_support l s).2 z) i
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp j] with w h
    simp [G,show chartTest e f w = 0 from h]
  have d : HasCompactSupport G := (chart_support l s).1.mul_left
  rw [← integral_indicator e.open_target.measurableSet]
  have m : e.target.indicator (fun z => density e y z * f (e.symm z)) = G := by
    ext z
    by_cases i : z ∈ e.target <;> simp [G,chartTest,i]
  rw [m]
  apply b.integral_pos_of_hasCompactSupport_nonneg_ne_zero d _ (x:=e y)
  · simpa [G, chartTest, e.map_source k, e.left_inv k] using
      mul_ne_zero (a.positive k (e.map_source k)).ne' v
  intro z
  by_cases i : z ∈ e.target
  · simpa [G,chartTest,i] using mul_nonneg (a.positive k i).le (u (e.symm z))
  simp [G,chartTest,i]


omit a k in
private theorem ratio {a b c d p t : ℝ} (hd : 0 < d) (hp : 0 < p) (e : b * p = t * a) (h : d * p
  = t * c) : a = c/d*b := by
  rw [div_mul_eq_mul_div,eq_div_iff hd.ne']
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc,mul_assoc c,h,e]
  ring

theorem Frame.normalize (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    (s : tsupport g ⊆ e.source) (l : HasCompactSupport g) (c : Continuous g) (u : 0
      ≤ g) (v : g y ≠ 0) :
    ∃ ρ, DensityChart I μ ν e ρ := by
  have d := a.mass k ν s l c u v
  have j := c.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=μ) l u v
  have p : 0 < ∫ x, g x⁻¹ ∂μ :=
    (c.comp (Homeomorph.inv X).continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (l.comp_homeomorph (Homeomorph.inv X)) (fun x => u x⁻¹) (x:=y⁻¹) (by rwa [inv_inv])
  let C := (∫ x, g x ∂μ) / ∫ z in e.target, density e y z * g (e.symm z) ∂ν
  have t : 0 < C := div_pos j d
  refine ⟨fun z => C * density e y z,a.forward,a.inverse,
    fun z h => contDiffAt_const.mul (a.regular k h),fun z h => mul_pos t (a.positive k h),?_⟩
  intro f w m h
  simp only [mul_assoc,integral_const_mul]
  have aa := a.average k μ ν h m w s l c
  have bb := a.average k μ ν s l c s l c
  exact ratio d p aa bb

omit a k

include a k in
theorem Frame.chart (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ ρ, DensityChart I μ ν e ρ := by
  obtain ⟨U,o,i,r,_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    e.open_source (singleton_subset_iff.mpr k)
  obtain ⟨g,b,c,l,q⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton
    o.isClosed_compl (disjoint_compl_right.mono_left i)
  have s : tsupport ⇑g ⊆ e.source :=
    (closure_mono (show Function.support ⇑g ⊆ U by
      intro x j;by_contra v;exact j (c v))).trans r
  have v : g y ≠ 0 := (show g y = 1 from b (mem_singleton _)).trans_ne one_ne_zero
  exact a.normalize k μ ν s l g.continuous (fun w => (q w).1) v

theorem smooth (I : ModelWithCorners ℝ E H) [LieGroup I ∞ X] [I.Boundaryless]
    (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] :
    SmoothDensity I μ ν := by
  intro x
  let e : OpenPartialHomeomorph X E :=
    ⟨⟨extChartAt I x,continuousOn_extChartAt x,continuousOn_extChartAt_symm x⟩,
      by
        change IsOpen (extChartAt I x).source
        rw [extChartAt_source]
        exact (chartAt H x).open_source,
      isOpen_extChartAt_target x⟩
  have b : Frame I e := ⟨fun y h => contMDiffOn_extChartAt.contMDiffAt
    (by rw [← extChartAt_source (I:=I)];exact e.open_source.mem_nhds h),
    fun z h => (contMDiffOn_extChartAt_symm x).contMDiffAt (e.open_target.mem_nhds h)⟩
  have i : x ∈ e.source := mem_extChartAt_source _
  obtain ⟨ρ,p⟩ := b.chart i μ ν
  exact ⟨e,ρ,p,i⟩

end HaarChart
end
end LiYau
