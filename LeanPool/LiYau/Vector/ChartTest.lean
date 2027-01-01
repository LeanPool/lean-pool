/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartIntegral
public import LeanPool.LiYau.Vector.ChartCaloric
public import LeanPool.LiYau.Vector.Hypoelliptic

/-! # Transporting compactly supported space-time tests through a chart -/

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
local notation "J" => 𝓘(ℝ,E)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "P" => ModelWithCorners.prod S I
local notation "Q" => ModelWithCorners.prod S J
variable {ι : Type*} [Fintype ι] {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E}
  {A : ι → X → ℝ} {w : ℝ → E → ℝ} {v u : ℝ → X → ℝ} {T : ℝ}
namespace DensityChart
variable (h : DensityChart I μ ν e (fun _ => 1))
include h

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [BorelSpace E] [IsManifold I ∞ X] [ν.IsAddHaarMeasure]
    [IsLocallyFiniteMeasure μ] in
theorem lift_test (c : ContMDiff Q S ∞ w.uncurry) (k : HasCompactSupport w.uncurry)
    (j : tsupport w.uncurry ⊆ Ioo 0 T ×ˢ e.target) :
    ∃ v : ℝ → X → ℝ, ContMDiff P S ∞ v.uncurry ∧ HasCompactSupport v.uncurry ∧
      tsupport v.uncurry ⊆ Ioo 0 T ×ˢ e.source ∧ ∀ t z, z ∈ e.target → w t z = v t (e.symm z) := by
  classical
  let v := fun t => e.source.indicator (w t ∘ e)
  let G := fun z : ℝ × E => (z.1,e.symm z.2)
  have g : ContinuousOn G (tsupport w.uncurry) := continuousOn_fst.prodMk
    (e.symm.continuousOn.comp continuousOn_snd (fun _ m => (j m).2))
  have p := k.isCompact.image_of_continuousOn g
  have b : tsupport v.uncurry ⊆ G '' tsupport w.uncurry := by
    apply closure_minimal _ p.isClosed
    rintro ⟨t,x⟩ i
    change e.source.indicator (w t ∘ e) x ≠ 0 at i
    by_cases m : x ∈ e.source
    · rw [indicator_of_mem m] at i
      exact ⟨(t,e x),subset_tsupport _ i,Prod.ext rfl (e.left_inv m)⟩
    exact (i (indicator_of_notMem m _)).elim
  have s : tsupport v.uncurry ⊆ Ioo 0 T ×ˢ e.source :=
    b.trans (image_subset_iff.mpr fun _ m => ⟨(j m).1,e.map_target (j m).2⟩)
  refine ⟨v,?_,p.of_isClosed_subset (isClosed_tsupport _) b,s,?_⟩
  · intro z
    by_cases i : z.2 ∈ e.source
    · have a : ContMDiffAt P Q ∞ (fun z : ℝ × X => (z.1,e z.2)) z :=
        contMDiffAt_fst.prodMk ((h.forward _ i).comp _ contMDiffAt_snd)
      apply ((c _).comp _ a).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (e.open_source.mem_nhds i)] with y m
      exact indicator_of_mem m _
    have n : z ∉ tsupport v.uncurry := fun m => i (s m).2
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp n)
  intro t z i
  simp [v,e.map_target i,e.right_inv i]

variable [μ.IsOpenPosMeasure]

theorem pull_adjoint_test (a : ChartFields V Y e)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (c : ContMDiff P S ∞ v.uncurry) (d : ∀ t z, z ∈ e.target → w t z = v t (e.symm z))
    (z : ℝ × E) (i : z.2 ∈ e.target) :
    adjointTest Y (euclideanCorrection Y) w z = adjointTest V A v (z.1,e.symm z.2) := by
  have l : w z.1 =ᶠ[𝓝 z.2] v z.1 ∘ e.symm :=
    (e.open_target.eventually_mem i).mono fun y j => d _ y j
  have m : (fun t => w t z.2) = fun t => v t (e.symm z.2) := funext fun _ => d _ _ i
  unfold adjointTest dt
  rw [m,laplace_congr _ _ l,h.pull_laplace a i b (Eventually.of_forall c)]

end DensityChart
end
end LiYau.VectorForm
