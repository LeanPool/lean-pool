/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DensityChart
public import LeanPool.LiYau.Vector.Bump

/-! # A smooth positive density has full support and is locally finite -/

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
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]

omit [IsManifold I ∞ X] [FiniteDimensional ℝ E] [BorelSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] in
theorem DensityChart.pos (h : DensityChart I μ ν e ρ) (c : CMDiff ∞ f)
    (k : HasCompactSupport f) (s : tsupport f ⊆ e.source) (p : ∀ z, 0 ≤ f z)
    (x : X) (j : 0 < f x) : 0 < ∫ z, f z ∂μ := by
  let G := fun z => ρ z * chartTest e f z
  have E : (∫ z, f z ∂μ) = ∫ z, G z ∂ν := by
    rw [h.integral f c.continuous k s,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=e.target) (f:=G)
        (fun z hz => by simp [G,chartTest,hz])]
    exact setIntegral_congr_fun e.open_target.measurableSet fun z hz => by simp [G,chartTest,hz]
  rw [E]
  have C : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ e.target
    · exact (h.smooth z hz).continuousAt.mul (h.test_smooth c k s).continuous.continuousAt
    have i : z ∉ tsupport (chartTest e f) := mt (@(chart_support k s).2 z) hz
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp i] with y hy
    simp [G,hy]
  refine C.integral_pos_of_hasCompactSupport_nonneg_ne_zero (chart_support k s).1.mul_left
    (fun z => ?_) (x:=e x) ?_
  · change 0 ≤ ρ z * chartTest e f z
    by_cases hz : z ∈ e.target
    · simp [chartTest,hz,mul_nonneg (h.positive _ hz).le (p _)]
    simp [chartTest,hz]
  have a := s (subset_tsupport f (show x ∈ Function.support f from j.ne'))
  have b := e.map_source a
  simpa [G,chartTest,b,e.left_inv a] using (mul_pos (h.positive _ b) j).ne'

omit [BorelSpace X] in
theorem SmoothDensity.test (h : SmoothDensity I μ ν) {U : Set X} (o : IsOpen U) (m : x ∈ U) :
    ∃ f : X → ℝ, CMDiff ∞ f ∧ tsupport f ⊆ U ∧ f =ᶠ[𝓝 x] 1 ∧ 0 < ∫ z, f z ∂μ := by
  obtain ⟨e,ρ,r,a⟩ := h x
  obtain ⟨f,c,k,s,p,t⟩ := bump I isCompact_singleton (o.inter e.open_source)
    (singleton_subset_iff.mpr ⟨m,a⟩)
  have w := t x (mem_singleton x)
  exact ⟨f,c,s.trans inter_subset_left,w,r.pos c k (s.trans inter_subset_right)
    (fun z => (p z).1) x (by rw [show f x = 1 from w.self_of_nhds]; exact one_pos)⟩

omit [BorelSpace X] in
theorem SmoothDensity.locallyFinite (h : SmoothDensity I μ ν) : IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  obtain ⟨f,_,_,w,j⟩ := h.test isOpen_univ (mem_univ x)
  refine ⟨{z | 1 ≤ f z},?_,(Integrable.of_integral_ne_zero j.ne').measure_ge_lt_top one_pos⟩
  filter_upwards [w] with z hz
  exact le_of_eq hz.symm

omit [BorelSpace X] in
theorem SmoothDensity.full (h : SmoothDensity I μ ν) : μ.IsOpenPosMeasure := by
  constructor
  rintro U o ⟨x,hx⟩
  obtain ⟨f,_,s,_,j⟩ := h.test o hx
  intro e
  apply j.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_iff.mpr (show μ {x | ¬ x ∉ U} = 0 by simpa using e)] with z hz
  exact image_eq_zero_of_notMem_tsupport (fun i => hz (s i))

end VectorForm
end
end LiYau
