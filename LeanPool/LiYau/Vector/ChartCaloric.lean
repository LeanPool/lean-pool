/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartCorrection

/-! # The heat equation in volume coordinates -/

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
variable {A : ι → X → ℝ}
namespace DensityChart
variable (h : DensityChart I μ ν e (fun _ => 1))
include h
variable {u : ℝ → X → ℝ} {t : ℝ}
local notation "T" => 𝓘(ℝ,ℝ)

omit [BorelSpace X] [BorelSpace E] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem pull_test (a : ChartFields V Y e) (j : z ∈ e.target)
    {f : X → ℝ} (c : ContMDiffAt I T ∞ f (e.symm z)) (i : ι) :
    horizontal (Y i) (f ∘ e.symm) z = horizontal (V i) f (e.symm z) := by
  rw [horizontal,horizontal,mvfderiv_comp_apply _ (c.mdifferentiableAt (by simp))
    ((h.inverse _ j).mdifferentiableAt (by simp)),h.inverse_push a j]

variable [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem pull_laplace (a : ChartFields V Y e) (j : z ∈ e.target)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i)) (c : Joint I u t (e.symm z)) :
    laplace Y (euclideanCorrection Y) (u t ∘ e.symm) z = laplace V A (u t) (e.symm z) := by
  apply Finset.sum_congr rfl
  intro i _
  have g : horizontal (Y i) (u t ∘ e.symm) =ᶠ[𝓝 z] horizontal (V i) (u t) ∘ e.symm := by
    have q : ContinuousAt (fun y => (t,e.symm y)) z :=
      continuousAt_const.prodMk (e.continuousAt_symm j)
    filter_upwards [e.open_target.mem_nhds j,q.eventually c] with y m d
    exact h.pull_test a m (d.comp _ (contMDiffAt_const.prodMk contMDiffAt_id)) i
  rw [horizontal_congr _ g,h.pull_test a j (f:=horizontal (V i) (u t)) (c.diff _).space,
    h.adjoint_eq a j b,h.pull_test a j c.space]

theorem pull_caloric (a : ChartFields V Y e)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    {S : Set (ℝ × E)} {R : Set (ℝ × X)}
    (k : ∀ q ∈ S, q.2 ∈ e.target ∧ (q.1, e.symm q.2) ∈ R) (c : Caloric V A u R) :
    Caloric Y (euclideanCorrection Y) (fun s => u s ∘ e.symm) S := by
  intro q i
  let G := fun p : ℝ × E => (p.1,e.symm p.2)
  have g (y : ℝ × E) (j : y.2 ∈ e.target) :
      ContMDiffAt (ModelWithCorners.prod T J) (ModelWithCorners.prod T I) ∞ G y :=
    contMDiffAt_fst.prodMk ((h.inverse _ j).comp _ contMDiffAt_snd)
  obtain ⟨j,l⟩ := k q i
  filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds
    (show q ∈ Prod.snd ⁻¹' e.target from j),
    (g q j).continuousAt.eventually (eventually_eventually_nhds.mpr (c _ l))] with y v m
  have p : Joint I u y.1 (e.symm y.2) := m.mono fun _ t => t.1
  refine ⟨m.self_of_nhds.1.comp y (g y v),?_⟩
  rw [h.pull_laplace a v b p]
  exact m.self_of_nhds.2

end DensityChart
end
end LiYau.VectorForm
