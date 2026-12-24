/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartTest

/-! # The weak equation in volume coordinates -/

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
/-- The locally square-integrable distributional equation on an open Euclidean strip. -/
def ChartEquation (ν : Measure E) (Y : ι → Field J E) (T : ℝ) (U : Set E)
    (w : ℝ → E → ℝ) :=
  (∀ K : Set (ℝ × E), IsCompact K → K ⊆ Ioo 0 T ×ˢ U →
    MemLp w.uncurry 2 (((volume : Measure ℝ).prod ν).restrict K)) ∧
  ∀ v : ℝ → E → ℝ, ContMDiff Q S ∞ v.uncurry → HasCompactSupport v.uncurry →
    tsupport v.uncurry ⊆ Ioo 0 T ×ˢ U →
    Integrable (adjointTest Y (euclideanCorrection Y) v * w.uncurry)
      ((volume : Measure ℝ).prod ν) ∧
    (∫ z, (adjointTest Y (euclideanCorrection Y) v * w.uncurry) z
      ∂((volume : Measure ℝ).prod ν)) = 0

/-- Euclidean parabolic regularity input from Hörmander (1967), Theorem 1.1,
in the sum-of-squares application of the manuscript's local estimates section.
Rank is required only on the open spatial domain. -/
def HormanderInput (ν : Measure E) (ι : Type*) [Fintype ι] :=
  ∀ Y : ι → Field J E, ∀ U : Set E, IsOpen U → (∀ z ∈ U, BracketRank Y z) →
    ∀ T > 0, ∀ w, ChartEquation ν Y T U w →
      ∃ v : ℝ → E → ℝ,
        (∀ᵐ z ∂((volume : Measure ℝ).prod ν), z ∈ Ioo 0 T ×ˢ U → v z.1 z.2 = w z.1 z.2) ∧
        ∀ z ∈ Ioo 0 T ×ˢ U, ContMDiffAt Q S ∞ v.uncurry z

namespace DensityChart
variable (h : DensityChart I μ ν e (fun _ => 1))
include h
variable [μ.IsOpenPosMeasure]

theorem equation_on {U : Set X} (r : e.source ⊆ U)
    (a : ChartFields V Y e)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (p : DistributionalOn μ V A T U u) :
    ChartEquation ν Y T e.target (fun t => u t ∘ e.symm) := by
  refine ⟨fun _ k i => h.chart_square_on r p.1 k i,?_⟩
  intro w c k j
  obtain ⟨v,C,K,L,D⟩ := h.lift_test c k j
  obtain ⟨m,n⟩ := p.2 v C K (L.trans (prod_mono_right r))
  refine h.chart_integral ?_ ?_ ?_ m n
  · intro z i
    have d : adjointTest V A v z ≠ 0 := left_ne_zero_of_mul (show
      adjointTest V A v z * u.uncurry z ≠ 0 from i)
    exact ⟨mem_univ _,(L (adjoint_support d)).2⟩
  · intro z i
    have d : adjointTest Y (euclideanCorrection Y) w z ≠ 0 :=
      left_ne_zero_of_mul (show adjointTest Y (euclideanCorrection Y) w z *
        u z.1 (e.symm z.2) ≠ 0 from i)
    exact ⟨mem_univ _,(j (adjoint_support d)).2⟩
  intro z i
  simp only [Pi.mul_apply,h.pull_adjoint_test a b C D z i]
  rfl

theorem equation (a : ChartFields V Y e)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (p : Distributional μ V A T u) :
    ChartEquation ν Y T e.target (fun t => u t ∘ e.symm) :=
  h.equation_on (subset_univ _) a b p

end DensityChart
end
end LiYau.VectorForm
