/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Order.Group.Bounds
public import LeanPool.LiYau.Lie.BoxLower
public import LeanPool.LiYau.Lie.WeightPath

/-! # Two-sided metric ball inclusions for bracket-generating groups -/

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

variable [LocallyCompactSpace X] [SecondCountableTopology X]

omit [I.Boundaryless] in
theorem Box.upper (h : Box W P Q ρ N) (b : Reachable V) {a : ℝ} (p : 0 < a) :
    ∃ c > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t < c*r, ∀ x, Travel V 1 x t →
      x ∈ P '' (W.scale r '' closedBall 0 a) := by
  obtain ⟨d,q,k⟩ := travel_near b h.near
  let c := min a ρ / speedBound V
  have i : 0 < c := div_pos (lt_min p h.pos) (speed_pos _)
  refine ⟨c,i,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.pos),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos q i))] with r hr s l
  have y : 0 < r := hr
  have e : c*r < d := (lt_div_iff₀' i).mp l
  intro t m x j
  have z : speedBound V/r*t < min a ρ := by
    calc
      _ < speedBound V/r*(c*r) := mul_lt_mul_of_pos_left m (div_pos (speed_pos V) y)
      _ = _ := by unfold c; field_simp [y.ne',(speed_pos V).ne']
  have g : ‖W.scale r⁻¹ (Q x)‖ ≤ speedBound V/r*t := by
    simpa [h.chart.zero] using h.path y s k j (Travel.refl _ _) (by simpa using m.trans e)
      (by simpa [h.chart.zero] using (lt_min_iff.mp z).2)
  refine ⟨Q x,⟨W.scale r⁻¹ (Q x),?_,W.cancel y.ne' _⟩,h.right x (k _ (m.trans e) _ j)⟩
  simpa using g.trans (lt_min_iff.mp z).1.le

theorem Box.ball_box [IsTopologicalGroup X] (h : Box W P Q ρ N) (b : ControlDistance V) :
    ∃ a > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ball (1:X) (c*r) ⊆ P '' (W.scale r '' closedBall 0 a) ∧
      P '' (W.scale r '' closedBall 0 a) ⊆ ball (1:X) (C*r) := by
  have l : Reachable V := by
    intro x
    obtain ⟨t,j,_⟩ := (b 1 x).exists_between_self_add one_pos
    exact ⟨t,j⟩
  obtain ⟨a,p,C,q,d⟩ := h.lower
  obtain ⟨c,i,e⟩ := h.upper l p
  refine ⟨a,p,c,i,C,q,?_⟩
  filter_upwards [d,e] with r u k
  constructor
  · intro x j
    rw [mem_ball,dist_comm] at j
    obtain ⟨t,m,_,n⟩ := (b 1 x).exists_between_self_add (sub_pos.mpr j)
    exact k t (by linarith) x m
  rintro _ ⟨_,⟨v,j,rfl⟩,rfl⟩
  obtain ⟨t,m,n⟩ := u v (by simpa using j)
  rw [mem_ball,dist_comm]
  exact ((b _ _).1 n).trans_lt m

end Weighted
end Horizontal
end
end LiYau
