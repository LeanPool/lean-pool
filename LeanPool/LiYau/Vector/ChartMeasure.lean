/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DensityChart
public import LeanPool.LiYau.Vector.Bump

/-! # Recovering the measures of sets in volume charts from smooth tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ]

section
variable {Y : Type*} [MeasurableSpace Y] {η : Measure Y} {f : Y → ℝ} {K U : Set Y}

theorem cutoff_measure_lower (k : MeasurableSet K) (j : Integrable f η)
    (b : ∀ y, 0 ≤ f y) (a : ∀ y ∈ K, f y = 1) :
    η K ≤ ENNReal.ofReal (∫ y, f y ∂η) := by
  rw [ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ b),← lintegral_indicator_one k]
  apply lintegral_mono
  intro y
  by_cases i : y ∈ K <;> simp [i,a]

theorem cutoff_measure_upper (o : MeasurableSet U) (j : Integrable f η)
    (b : ∀ y, f y ∈ Icc (0 : ℝ) 1) (a : Function.support f ⊆ U) :
    ENNReal.ofReal (∫ y, f y ∂η) ≤ η U := by
  rw [ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun y => (b y).1),
    ← lintegral_indicator_one o]
  apply lintegral_mono
  intro y
  by_cases i : y ∈ U
  · simpa [i] using ENNReal.ofReal_le_ofReal (b y).2
  have g : f y = 0 := Classical.byContradiction fun m => i (a m)
  simp [i,g]

end

namespace DensityChart
variable (h : DensityChart I μ ν e (fun _ => 1))
include h
theorem cutoff {K U : Set X} {W : Set E} (k : IsCompact K) (i : K ⊆ e.source)
    (o : IsOpen U) (j : K ⊆ U) (w : IsOpen W) (l : MapsTo e K W) :
    μ K ≤ ν W ∧ ν (e '' K) ≤ μ U := by
  have d := e.continuousOn.isOpen_inter_preimage e.open_source w
  obtain ⟨f,c,p,s,b,a⟩ := bump I k (o.inter d) (fun y m => ⟨j m,i m,l m⟩)
  have t : tsupport f ⊆ e.source := fun _ m => (s m).2.1
  have v := c.continuous.integrable_of_hasCompactSupport (μ:=μ) p
  have z := (h.test_smooth c p t).continuous.integrable_of_hasCompactSupport
    (μ:=ν) (chart_support p t).1
  have r : (∫ y, f y ∂μ) = ∫ y, chartTest e f y ∂ν := by
    rw [h.integral f c.continuous p t,chartTest,integral_indicator e.open_target.measurableSet]
    simp
  have q (y) : chartTest e f y ∈ Icc (0:ℝ) 1 := by
    by_cases m : y ∈ e.target
    · simpa [chartTest,m] using b (e.symm y)
    simp [chartTest,m]
  constructor
  · apply (cutoff_measure_lower k.measurableSet v (fun y => (b y).1)
      (fun y m => (a y m).self_of_nhds)).trans
    rw [r]
    apply cutoff_measure_upper w.measurableSet z q
    intro y m
    have H := (chart_support p t).2 (subset_tsupport _ m)
    have J : f (e.symm y) ≠ 0 := by simpa [chartTest,H] using m
    have L : e (e.symm y) ∈ W := (s (subset_tsupport _ J)).2.2
    rwa [e.right_inv H] at L
  have M := k.image_of_continuousOn (e.continuousOn.mono i)
  apply le_trans _ (cutoff_measure_upper o.measurableSet v b (fun _ m =>
    (s (subset_tsupport _ m)).1))
  rw [r]
  apply cutoff_measure_lower M.measurableSet z (fun y => (q y).1)
  rintro _ ⟨y,m,rfl⟩
  rw [chartTest, indicator_of_mem (e.map_source (i m)), Function.comp_apply, e.left_inv (i m)]
  exact (a y m).self_of_nhds

theorem measure {U : Set X} {W : Set E} (u : MeasurableSet U) (v : MeasurableSet W)
    (s : U ⊆ e.source) (t : W ⊆ e.target) (a : MapsTo e U W)
    (b : MapsTo e.symm W U) : μ U = ν W := by
  let _ := FiniteDimensional.proper ℝ E
  apply le_antisymm
  · rw [u.measure_eq_iSup_isCompact μ,W.measure_eq_iInf_isOpen ν]
    refine iSup_le fun K => iSup_le fun j => iSup_le fun k =>
      le_iInf fun T => le_iInf fun l => le_iInf fun o => ?_
    exact (h.cutoff k (j.trans s) isOpen_univ (subset_univ K) o
      (fun _ m => l (a (j m)))).1
  rw [v.measure_eq_iSup_isCompact ν,U.measure_eq_iInf_isOpen μ]
  refine iSup_le fun K => iSup_le fun j => iSup_le fun k =>
    le_iInf fun T => le_iInf fun l => le_iInf fun o => ?_
  have p := k.image_of_continuousOn (e.symm.continuousOn.mono (j.trans t))
  have m : e.symm '' K ⊆ U := image_subset_iff.mpr fun _ q => b (j q)
  apply le_trans _ (h.cutoff p (m.trans s) o (m.trans l) isOpen_univ
    (fun _ _ => mem_univ _)).2
  exact measure_mono fun z q => ⟨_,mem_image_of_mem _ q,e.right_inv (t (j q))⟩

end DensityChart
end
end LiYau.VectorForm
