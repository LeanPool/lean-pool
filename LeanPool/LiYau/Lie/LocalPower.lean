/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.BallVolume
public import LeanPool.LiYau.Lie.WeakEntropy

/-! # The volume power law from the Hörmander hypothesis -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable {W : Weights (adLayer V)}
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E}
local notation "φ" => extChartAt I (1:X)
variable {ρ : ℝ} {N : Set X}
open scoped Pointwise
open FormData.IsDirichlet
variable [LocallyCompactSpace X] [SecondCountableTopology X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]

open FormData.IsDirichlet.Kernel
variable (μ : Measure X) [μ.IsHaarMeasure]

theorem power (W : Weights (adLayer V)) (b : ControlDistance V) :
    PowerVolume μ (𝓝[>] (0:ℝ)) W.dimension := by
  obtain ⟨P,Q,ρ,N,h⟩ := box_exists W
  obtain ⟨c,q,C,p,l,y,L,z,k⟩ := h.comparison μ b
  have t (a : ℝ) (i : 0 < a) : Tendsto (fun r : ℝ => r/a) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using! ((continuous_id.div_const a).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos hr i
  refine ⟨l/C ^ W.dimension,L/c^W.dimension,by positivity,by positivity,?_⟩
  filter_upwards [(t C p).eventually k,(t c q).eventually k] with r u v
  obtain ⟨a,_⟩ := u
  obtain ⟨_,d⟩ := v
  rw [mul_div_cancel₀ _ p.ne',div_pow] at a
  rw [mul_div_cancel₀ _ q.ne',div_pow] at d
  rw [Real.rpow_natCast]
  constructor
  · convert a using 1
    ring
  convert d using 1
  ring

theorem local_doubling (h : Hormander V) (b : ControlDistance V) :
    ∃ R > 0, ∃ c ≥ 1, VolumeBound μ R c := by
  let : IsIsometricSMul X X := b.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) b.metric)
  obtain ⟨w⟩ := weights_exist (adLayer_mono V) (hormander_iff_rank.mp h)
  exact (power μ w b).small

end Weighted
open FormData.IsDirichlet

variable [PreconnectedSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h

theorem Hormander.power :
    let : MetricSpace X := h.generates.metric
    ∃ d : ℕ, PowerVolume μ (𝓝[>] (0:ℝ)) d := by
  have b := h.generates.control
  have i := h.generates
  intro
  have k : ControlDistance V := b
  have g : Generates V := i
  obtain ⟨w⟩ := weights_exist (adLayer_mono V) ((generates_iff_rank V).mp g)
  exact ⟨_,Weighted.power μ w k⟩

end Horizontal
end
end LiYau
