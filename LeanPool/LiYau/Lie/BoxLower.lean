/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AttainFull
public import LeanPool.LiYau.Lie.WeightBounds

/-! # A weighted coordinate box inside each small control ball -/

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

theorem Box.lower [IsTopologicalGroup X] (h : Box W P Q ρ N) :
    ∃ a > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ v : E, ‖v‖ ≤ a → ∃ s < C*r, Travel V 1 (P (W.scale r v)) s := by
  obtain ⟨F,J,M,k,e,C,p,l⟩ := attainable_identity W
  have j : ∀ᶠ z : ℝ × E in 𝓝 (0,0), ‖J z - 1‖ < 1/8 :=
    (k.diff.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [e]))
  have q := (k.small.eventually (eventually_mem_set.mpr h.near)).and
    (j.and (k.law.and l))
  obtain ⟨d,b,i⟩ := Metric.mem_nhds_iff.mp q
  let R := min d ρ
  have w : 0 < R := lt_min b h.pos
  have o : R ≤ ρ := min_le_right _ _
  refine ⟨R/8,by positivity,C+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds w),
    mem_nhdsWithin_of_mem_nhds k.center] with r hr s f
  have y : 0 < r := hr
  have t : r < ρ := lt_of_lt_of_le s o
  have g (u : E) (m : ‖u‖ ≤ R/4) : (r,u) ∈ ball ((0:ℝ),(0:E)) d := by
    have d₁ : r < d := lt_of_lt_of_le s (min_le_left _ _)
    have d₂ : ‖u‖ < d := by linarith [show R ≤ d from min_le_left _ _]
    simpa [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos y] using And.intro d₁ d₂
  let G := fun u => W.scale r⁻¹ (Q (F r u))
  have z (u : E) (m : ‖u‖ ≤ R/4) :
      HasFDerivAt G (pull W Q r (F r u) * J (r,u)) u := by
    obtain ⟨a,_,j,_⟩ := i (g u m)
    exact pull_chain W (j y.ne').1 (h.smooth _ a)
  have c : ContinuousOn G (closedBall 0 (R/4)) := fun u m =>
    (z u (by simpa using m)).continuousAt.continuousWithinAt
  have g₀ : G 0 = 0 := by simp [G,f,h.chart.zero]
  have z' := image_cover w c g₀ (by
    intro u m a
    obtain ⟨i₀,l₀,_⟩ := i (g u m)
    refine ⟨(z u m).differentiableAt,?_⟩
    rw [(z u m).fderiv]
    exact (h.bounds r y t (F r u) i₀ (a.trans_le o)).2 _ l₀)
  intro v m
  obtain ⟨u,n,rfl⟩ := z' (show v ∈ closedBall 0 (R/8) by simpa using m)
  obtain ⟨i₀,_,_,l₀⟩ := i (g u (by simpa using n))
  obtain ⟨a₁,j₁,b₁⟩ := l₀ y
  unfold G
  rw [W.cancel y.ne',h.right (F r u) i₀]
  exact ⟨a₁,j₁.trans_lt (by change C*r < _;linarith),b₁⟩

end Weighted
end Horizontal
end
end LiYau
