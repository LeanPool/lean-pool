/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Classical
public import LeanPool.LiYau.Form.SlopeHeat

/-! # The horizontal energy and time derivative bounds are automatic -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open Curvature
variable {p : ℝ → X → X → ℝ} (K : (A.dirichlet s).Kernel p) {t : ℝ}
include K

theorem finite_time (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    FiniteSize μ (fun r x => (timeD (evolve μ p f) r x)^2) := by
  obtain ⟨_,v,_,e,_⟩ := A.generator s c k
  intro a t i _
  refine ⟨‖v‖^2,fun r hr => ?_⟩
  have j := i.trans_le hr.1
  have b : ⇑((A.dirichlet s).heat r v) =ᵐ[μ] timeD (evolve μ p f) r := by
    rw [evolve_time s K c k j]
    exact (K.heat_version j _).trans (Eventually.of_forall fun z => (K.pair_eq j z e).symm)
  obtain ⟨l,h⟩ := FormData.sq_L2 _ b
  exact ⟨l,h.le.trans (pow_le_pow_left₀ (norm_nonneg _) ((A.dirichlet s).heat_contract r v) _)⟩

theorem finite_horizontal [I.Boundaryless] (q : SmoothKernel I p)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    FiniteSize μ (fun r => A.pair (evolve μ p f r) (evolve μ p f r)) := by
  have := s.full
  let H := A.dirichlet s
  have e := A.isClosure s
  obtain ⟨v,_,b,_,_⟩ := A.generator s c k
  intro a t i _
  let G := fun r => H.formSlope e.dominant (H.heatLift ((A.form μ).j v) r)
  have l : ContinuousOn G (Icc a t) :=
    (H.formSlope_lipschitz e.dominant).continuous.comp_continuousOn
      ((H.heatLift_smooth _).continuousOn.mono (fun _ hr => i.trans_le hr.1))
  obtain ⟨B,h⟩ := isCompact_Icc.exists_bound_of_continuousOn l
  refine ⟨B^2,fun r hr => ?_⟩
  have j := i.trans_le hr.1
  have z : ⇑((A.form μ).j (H.heatLift ((A.form μ).j v) r)) =ᵐ[μ] evolve μ p f r :=
    K.heatLift_rep H j b
  obtain ⟨d,y⟩ := H.localGamma_energy e.dominant z
  have l := e.gamma_smooth ((evolve_smooth (μ:=μ) q c.continuous k).slice j)
  refine ⟨d.congr l,?_⟩
  rw [← integral_congr_ae l,← y,← H.formSlope_norm e.dominant]
  exact pow_le_pow_left₀ (norm_nonneg _) (h r hr) 2
end DiffusionSymbol
end
end LiYau
