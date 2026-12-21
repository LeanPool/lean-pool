/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Unit

/-! # A finite net at every fixed fraction of normal word length -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
open Weighted LiYau.Rotation
variable {N : ℕ} {L R : E →L[ℝ] E →L[ℝ] E} (W : Weights (layers L N))
variable {F G : ℝ → E → X} {J M K : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E} {u : E} {ρ C D : ℝ}

open NormedSpace
open Large (Line)
variable {U Y : Submodule ℝ E}
local notation "adG" => adjointDerivative I X
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {α β : ℝ → E} {D₁ : ℝ × E → E →L[ℝ] E}


variable {D₀ : Type*} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  {q : E →L[ℝ] D₀} {j : D₀ →L[ℝ] E} {C₀ : E →L[ℝ] D₀}

open LiYau.Levi

variable {W : Weights (layers L N)} {P₀ : E → X} {v₀ : E}

open Large (body_comp field_inj cast_field)

variable {v₁ v₂ : E}

variable (b₀ : ∀ x, q (j x) = x) (stable : ∀ g : X, ∀ w, q w = 0 → q (Ad I g w) = 0)
variable (h : Leaves V W q j C₀ F ρ C)

include b₀ stable h

theorem Leaves.net (d : ControlDistance V) : Balanced.Cover (steps I X q) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : IsIsometricSMul X X := d.isometric
  intro ε p
  let α := ρ/(2*C*C)
  have hc := h.large
  have hp := h.pos
  have a : 0 < α := by unfold α; positivity
  let D := C/(α*ε)
  have l : 0 < D := by unfold D;positivity
  let δ := ρ/(1+C*C*‖scale W D⁻¹‖)
  have b : 0 < δ := by unfold δ; positivity
  let A := closedBall (0:E) (ρ/2) ∩ {v | C₀ v = 0}
  have j : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_eq C₀.continuous continuous_const)
  obtain ⟨Z,y⟩ := j.elim_finite_subcover
    (fun z : A => Metric.ball (z:E) δ) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self b⟩)
  classical
  refine ⟨Z.card,?_⟩
  have f : Tendsto (fun n : ℕ => α/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have z := f.const_mul D
  rw [mul_zero] at z
  filter_upwards [f.eventually (gt_mem_nhds hp),z.eventually (gt_mem_nhds hp)] with n hr hd
  let r := α/((n:ℝ)+1)
  have i : 0 < r := by unfold r; positivity
  refine ⟨Z.image (fun v => F r v.val),Finset.card_image_le,fun xs e k => ?_⟩
  have g : C*(C*r)*xs.length = ρ/2 := by rw [e,Nat.cast_succ];unfold r α; field_simp
  obtain ⟨v,u,m,q₁⟩ := h.word b₀ stable i hr xs k (g.trans_lt (half_lt_self hp))
  have hv : v ∈ A := ⟨by simpa [g] using q₁,m⟩
  obtain ⟨w,hw,h₀⟩ := mem_iUnion₂.mp (y hv)
  refine ⟨_,Finset.mem_image_of_mem (fun v : A => F r v.val) hw,?_⟩
  have b₁ := (lt_div_iff₀ (by positivity : 0 < 1+C*C*‖scale W D⁻¹‖)).mp (mem_ball.mp h₀)
  obtain ⟨s,o,H⟩ := h.compare b₀ stable w.property.2 m i hr l hd w.property.1 hv.1
    (by nlinarith [dist_nonneg (x:=v) (y:=w.val)])
  have E : C*(D*r)⁻¹ = ((n:ℝ)+1)*ε := by unfold D r;field_simp
  have L := ((d _ _).1 H).trans o
  rw [E,← dist_mul_left (F r w.val) 1,mul_one,mul_inv_cancel_left,dist_comm,u] at L
  exact L

end Blow
end
end LiYau.Horizontal
