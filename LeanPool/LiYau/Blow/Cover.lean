/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Compare
public import LeanPool.LiYau.Group.Nash

/-! # A large-scale covering bound for auxiliary bracket charts -/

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
variable {W : Weights (layers L N)}
omit [I.Boundaryless]
open FormData.IsDirichlet.Kernel

theorem Atlas.cover (h : Atlas V W F ρ C) (d : ControlDistance V) :
    ∃ (S : Finset E), ∀ᶠ R : ℝ in atTop, ∃ f : E → X,
      Metric.ball 1 (2*R) ⊆ ⋃ a ∈ S, Metric.ball (f a) R := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : IsIsometricSMul X X := d.isometric
  let α := ρ/(4*C*rate V C)
  have g := h.rate_pos
  have p := h.pos
  have hc := h.large
  have a : 0 < α := by unfold α; positivity
  let D := 2*C/α
  have u := h.large
  have l : 0 < D := by unfold D; positivity
  let δ := ρ/(1+C*C*‖scale W D⁻¹‖)
  have b : 0 < δ := by unfold δ; positivity
  let A := closedBall (0:E) (ρ/2)
  obtain ⟨Z,q⟩ := (isCompact_closedBall (0:E) (ρ/2)).elim_finite_subcover
    (fun z : A => Metric.ball (z:E) δ) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self b⟩)
  classical
  refine ⟨Z.image Subtype.val,?_⟩
  have y : Tendsto (fun R : ℝ => α/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have z := y.const_mul D
  rw [mul_zero] at z
  filter_upwards [eventually_gt_atTop (0:ℝ),y.eventually (gt_mem_nhds p),
    z.eventually (gt_mem_nhds p)] with R hR hr hd
  let r := α/R
  have i : 0 < r := by unfold r; positivity
  have e : C*(rate V C*r)*(2*R) ≤ ρ/2 := by unfold r α; field_simp; linarith
  refine ⟨F r,fun x hx => ?_⟩
  obtain ⟨v,hv,rfl⟩ := h.ball i hr d e hx
  obtain ⟨w,hw,h₀⟩ := mem_iUnion₂.mp (q hv)
  refine mem_iUnion₂.mpr ⟨w.val,Finset.mem_image_of_mem _ hw,?_⟩
  have m := (lt_div_iff₀ (by positivity : 0 < 1+C*C*‖scale W D⁻¹‖)).mp (mem_ball.mp h₀)
  obtain ⟨s,o,H⟩ := h.compare i hr l hd w.property hv (by nlinarith [dist_nonneg (x:=v) (y:=w.val)])
  have E : C*(D*r)⁻¹ = R/2 := by unfold D r;field_simp
  have L := ((d _ _).1 H).trans o
  rw [E,← dist_mul_left (F r w.val) 1,mul_one,mul_inv_cancel_left] at L
  rw [mem_ball,dist_comm]
  exact L.trans_lt (half_lt_self hR)

theorem Atlas.volume (h : Atlas V W F ρ C) (d : ControlDistance V)
    [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X] (μ : Measure X) [μ.IsHaarMeasure] :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, μ (Metric.ball (1:X) (2*R)) ≤ ENNReal.ofReal B
      * μ (Metric.ball 1 R) := by
  let : IsIsometricSMul X X := d.isometric
  obtain ⟨S,k⟩ := h.cover d
  refine ⟨S.card,?_⟩
  filter_upwards [k] with R hR
  obtain ⟨f,j⟩ := hR
  refine (measure_mono j).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp [group_ball μ,Finset.sum_const,nsmul_eq_mul]


end Blow
end
end LiYau.Horizontal
