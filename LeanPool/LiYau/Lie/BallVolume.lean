/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.BallBox
public import LeanPool.LiYau.Lie.InverseVolume

/-! # Small ball volume in the horizontal control metric -/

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

theorem Box.comparison (h : Box W P Q ρ N) (b : ControlDistance V) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ l > (0:ℝ), ∃ L > (0:ℝ),
    ∀ᶠ r in 𝓝[>] (0:ℝ), l*r^W.dimension ≤ μ.real (ball (1:X) (C*r)) ∧
      μ.real (ball (1:X) (c*r)) ≤ L*r^W.dimension := by
  let : IsIsometricSMul X X := b.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) b.metric)
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let ν := (Measure.addHaar : Measure E)
  obtain ⟨a,p,c,q,C,j,k⟩ := h.ball_box b
  obtain ⟨S,i,l,L,y,z,m⟩ := h.chart.compare ν μ
  let K := closedBall (0:E) a
  have v : 0 < ν.real K := ENNReal.toReal_pos
    (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds _ p)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨c,q,C,j,l*ν.real K,by positivity,L*ν.real K,by positivity,?_⟩
  have e (r : ℝ) : (ball (1:X) r)⁻¹ = ball 1 r := by
    ext x
    have d := dist_mul_left x x⁻¹ 1
    rw [mul_inv_cancel,mul_one,dist_comm 1] at d
    simp [mem_ball,d]
  filter_upwards [k,mem_nhdsWithin_of_mem_nhds (W.small i a),self_mem_nhdsWithin] with r d u hr
  obtain ⟨f,g,t⟩ := m _ u ((isCompact_closedBall _ _).image (W.scale r).continuous)
  rw [W.volume ν hr] at g t
  have b₁ : ball (1:X) (c*r) ⊆ (P '' (W.scale r '' K))⁻¹ := by
    rw [← e]
    exact fun _ w => d.1 w
  have b₂ : (P '' (W.scale r '' K))⁻¹ ⊆ ball (1:X) (C*r) := by
    rw [← e]
    exact fun _ w => d.2 w
  constructor
  · rw [mul_assoc,mul_comm (ν.real K)]
    exact g.trans (measureReal_mono b₂ measure_ball_lt_top.ne)
  rw [mul_assoc,mul_comm (ν.real K)]
  exact (measureReal_mono b₁ f.inv.measure_lt_top.ne).trans t

end Weighted
end Horizontal
end
end LiYau
