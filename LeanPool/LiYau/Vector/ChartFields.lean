/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartRank

/-! # Smooth Euclidean representatives on a smaller volume chart -/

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
local notation "J" => 𝓘(ℝ,E)
variable {ι : Type*} {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E} {x : X} {z : E}
open VectorField
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
omit [BorelSpace X]

omit [MeasurableSpace E] [BorelSpace E] in
theorem extend_germ {U : Set E} (k : IsOpen U) (i : z ∈ U) (f : E → E)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 z] f := by
  obtain ⟨r,p,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.mem_nhds i)
  let χ : ContDiffBump z := ⟨r/2,r,half_pos p,half_lt_self p⟩
  refine ⟨fun x => χ x • f x,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases j : x ∈ closedBall z r
    · exact χ.contDiff.contDiffAt.smul (h x (b j))
    apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds j] with y m
    change y ∉ closedBall z r at m
    rw [mem_closedBall] at m
    simp [χ.zero_of_le_dist (le_of_not_ge m)]
  filter_upwards [closedBall_mem_nhds z (half_pos p)] with x j
  simp [χ.one_of_mem_closedBall j]


theorem DensityChart.fields [Finite ι] (h : DensityChart I μ ν e (fun _ => 1))
    (i : x ∈ e.source) (V : ι → Field I X) :
    ∃ (F : OpenPartialHomeomorph X E) (Y : ι → Field J E),
      DensityChart I μ ν F (fun _ => 1) ∧ x ∈ F.source ∧ ChartFields V Y F := by
  choose g c d using fun j => extend_germ e.open_target (e.map_source i) _
    (fun z k => h.flux_smooth (V j) k)
  have f : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧
      ∀ j, g j z = DensityChart.flux e (fun _ => 1) (V j) z :=
    Eventually.and (e.open_target.mem_nhds (e.map_source i)) (eventually_all.mpr d)
  obtain ⟨U,l,o,u⟩ := _root_.mem_nhds_iff.mp f
  let R := (OpenPartialHomeomorph.refl E).restrOpen U o
  have s : R.source ⊆ e.target := fun _ j => (l j.2).1
  have t : DensityChart I μ ν (e.trans R) (fun _ => 1) :=
    h.flatten R s contDiff_id (fun _ _ => contDiffAt_id) fun z _ => by
      change (fderiv ℝ id z).det = 1
      rw [fderiv_id]
      exact map_one (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ)
  let Y : ι → Field J E := fun j =>
    ⟨g j,contMDiff_vectorSpace_iff_contDiff.mpr (c j)⟩
  refine ⟨_,Y,t,⟨i,mem_univ _,u⟩,?_⟩
  intro y m j
  have v : e y ∈ U := m.2.2
  have b := (l v).2 j
  rw [DensityChart.flux,one_smul,e.left_inv m.1] at b
  exact b.symm

end
end LiYau.VectorForm
