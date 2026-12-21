/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LargeChart

/-! # Horizontal paths remain in a controlled part of the large chart -/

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
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Large
open Weighted
variable {N : ℕ} (W : Weights (layers V N))
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}

variable {P : E → X} {Q : X → E} {u : E} {ρ C : ℝ}

variable {W : Weights (layers V N)}
omit [I.Boundaryless]


theorem Atlas.rate_pos (h : Atlas W F ρ C) : 0 < rate V C := by
  have := h.large
  unfold rate
  positivity

theorem Atlas.path (h : Atlas W F ρ C) (i : 0 < r) (j : r < ρ)
    (b : Travel V x y t) (e : F r u = x) (q : ‖u‖ + 2 * (rate V C * r) * t < ρ) :
    ∃ v, F r v = y ∧ ‖v‖ ≤ ‖u‖ + 2*(rate V C*r)*t := by
  have l := h.rate_pos
  induction b generalizing u with
  | @join x y z s t a b d f =>
    rw [mul_add,← add_assoc] at q ⊢
    obtain ⟨v,g,k⟩ :=
      d e (by linarith [mul_nonneg (show 0 ≤ 2*(rate V C*r) by positivity) b.nonneg])
    obtain ⟨w,p,m⟩ := f g ((add_le_add k le_rfl).trans_lt q)
    exact ⟨w,p,m.trans (add_le_add k le_rfl)⟩
  | @arc t γ p c a =>
    apply cover_path W i.ne' (h.chart _ i j) p (by positivity) c e q
    intro s hs
    obtain ⟨a,k,m⟩ := a s hs
    exact ⟨HasMFDerivAt.mdifferentiableAt m,h.speed i j k m⟩

theorem Atlas.ball (h : Atlas W F ρ C) (i : 0 < r) (j : r < ρ)
    (D : ControlDistance V) (q : 2 * (rate V C * r) * t ≤ ρ / 2) :
    Metric.ball 1 t ⊆ F r '' closedBall 0 (ρ/2) := by
  intro x hx
  obtain ⟨w,b,_,g⟩ := (D 1 x).exists_between (by rw [dist_comm]; exact mem_ball.mp hx)
  have l := h.rate_pos
  have a : ‖(0:E)‖ + 2*(rate V C*r)*w ≤ ρ/2 := by
    rw [norm_zero,zero_add]
    exact (mul_le_mul_of_nonneg_left g.le (by positivity)).trans q
  obtain ⟨v,e,k⟩ := h.path i j b (h.chart _ i j).center (a.trans_lt (half_lt_self h.pos))
  exact ⟨v,by simpa using k.trans a,e⟩

end Large
end Horizontal
end
end LiYau
