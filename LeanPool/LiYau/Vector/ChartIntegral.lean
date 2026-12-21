/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartProduct

/-! # Local square integrability and change of variables in space-time -/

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
local notation "τ" => (volume : Measure ℝ)
local notation "Ω" => (Measure.prod τ μ)
local notation "Λ" => (Measure.prod τ ν)
local notation "S₀" => (Set.prod (univ : Set ℝ) e.source)
local notation "T₀" => (Set.prod (univ : Set ℝ) e.target)
namespace DensityChart
variable (h : DensityChart I μ ν e (fun _ => 1))
include h

theorem chart_square_on {u : ℝ → X → ℝ} {T : ℝ}
    {U : Set X} (r : e.source ⊆ U)
    (b : ∀ K : Set (ℝ × X), IsCompact K → K ⊆ Ioo 0 T ×ˢ U →
      MemLp u.uncurry 2 ((Ω).restrict K))
    {K : Set (ℝ × E)} (k : IsCompact K) (j : K ⊆ Ioo 0 T ×ˢ e.target) :
    MemLp (fun z : ℝ × E => u z.1 (e.symm z.2)) 2 ((Λ).restrict K) := by
  let G := fun z : ℝ × E => (z.1,e.symm z.2)
  have c : ContinuousOn G K := continuousOn_fst.prodMk
    (e.symm.continuousOn.comp continuousOn_snd (fun _ m => (j m).2))
  have p := k.image_of_continuousOn c
  have v : G '' K ⊆ S₀ := image_subset_iff.mpr fun _ m =>
    ⟨mem_univ _,e.map_target (j m).2⟩
  have q := h.chart_back.restrict_preimage p.measurableSet
  rw [Measure.restrict_restrict_of_subset v] at q
  have d := (b _ p (image_subset_iff.mpr fun _ m =>
    ⟨(j m).1, r (e.map_target (j m).2)⟩)).comp_measurePreserving q
  have s : K ⊆ chartBack e ⁻¹' (G '' K) := by
    intro z m
    rw [mem_preimage,chartBack_eq (j m).2]
    exact mem_image_of_mem G m
  have t : K ⊆ T₀ := fun _ m => ⟨mem_univ _,(j m).2⟩
  have i := d.mono_measure (Measure.restrict_mono s le_rfl)
  rw [Measure.restrict_restrict_of_subset t] at i
  apply i.ae_eq
  filter_upwards [ae_restrict_mem k.measurableSet] with z m
  simp [chartBack_eq (j m).2]

theorem chart_square {u : ℝ → X → ℝ} {T : ℝ}
    (b : ∀ K : Set (ℝ × X), IsCompact K → K ⊆ Ioo 0 T ×ˢ univ →
      MemLp u.uncurry 2 ((Ω).restrict K))
    {K : Set (ℝ × E)} (k : IsCompact K) (j : K ⊆ Ioo 0 T ×ˢ e.target) :
    MemLp (fun z : ℝ × E => u z.1 (e.symm z.2)) 2 ((Λ).restrict K) :=
  h.chart_square_on (subset_univ _) b k j

theorem chart_integral {f : ℝ × X → ℝ} {g : ℝ × E → ℝ}
    (a : Function.support f ⊆ S₀) (b : Function.support g ⊆ T₀)
    (l : ∀ z : ℝ × E, z.2 ∈ e.target → g z = f (z.1,e.symm z.2))
    (p : Integrable f Ω) (q : (∫ x, f x ∂Ω) = 0) :
    Integrable g Λ ∧ (∫ y, g y ∂Λ) = 0 := by
  have e' : g =ᵐ[(Λ).restrict T₀] f ∘ chartBack e := by
    filter_upwards [ae_restrict_mem ((isOpen_univ.prod e.open_target).measurableSet)]
      with z j
    rw [Function.comp_apply,chartBack_eq j.2,l z j.2]
  have r := memLp_one_iff_integrable.mpr
    ((integrableOn_iff_integrable_of_support_subset a).mpr p)
  constructor
  · exact (integrableOn_iff_integrable_of_support_subset b).mp
      (memLp_one_iff_integrable.mp ((r.comp_measurePreserving h.chart_back).ae_eq e'.symm))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=T₀)
    (fun z m => Classical.byContradiction fun v => m (b v)),integral_congr_ae e']
  have m := r.aestronglyMeasurable
  rw [← h.chart_back.map_eq] at m
  simp only [Function.comp_apply]
  rw [← integral_map h.chart_back.measurable.aemeasurable m,h.chart_back.map_eq,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z k => Classical.byContradiction fun v => k (a v))]
  exact q

end DensityChart
end
end LiYau.VectorForm
