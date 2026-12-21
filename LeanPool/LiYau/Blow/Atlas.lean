/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Lift
public import LeanPool.LiYau.Lie.Reverse

/-! # Ball inclusion for a uniformly controlled family of large charts -/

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
open Large (Speed)
/-- A family of scaled identity charts with uniform derivative and travel bounds. -/
structure Atlas (V : ι → GroupLieAlgebra I X) (W : Weights (layers L N)) (F : ℝ → E → X)
  (ρ C : ℝ) : Prop where
  pos : 0 < ρ
  large : 1 ≤ C
  chart : ∀ r : ℝ, 0 < r → r < ρ → Chart I (F r) (scale W r) ρ C
  cost : ∀ r : ℝ, 0 < r → r < ρ → ∀ u, ‖u‖ < ρ → ∃ t ≤ C*r⁻¹, Travel V 1 (F r u) t
  bound : ∀ r : ℝ, 0 < r → r < ρ → ‖W.normalized N r‖ ≤ C

/-- A speed bound for the scaled chart paths in terms of the generating fields. -/
def rate (V : ι → GroupLieAlgebra I X) (C : ℝ) := 1+C*(∑ i, ‖T (V i)‖)

variable {W : Weights (layers L N)}

omit [LieGroup I ∞ X] [I.Boundaryless] in
theorem Atlas.speed (h : Atlas V W F ρ C) (i : 0 < r) (j : r < ρ)
    (k : ∑ i, a i ^ 2 ≤ 1) (l : Velocity V γ s a) :
    Speed I γ s (scale W r) (rate V C*r) := by
  let v := T (∑ i, a i • V i)
  have g : ‖v‖ ≤ ∑ i, ‖T (V i)‖ := by
    unfold v
    rw [map_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have u := (Finset.single_le_sum (f:=fun i => (a i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans k
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [sq_abs (a i)])
  refine ⟨r • W.normalized N r v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos i,mul_comm (rate V C)]
    exact mul_le_mul_of_nonneg_left (((W.normalized N r).le_opNorm _).trans
      ((mul_le_mul (h.bound r i j) g (norm_nonneg _) (zero_le_one.trans h.large)).trans
        (le_add_of_nonneg_left zero_le_one))) i.le
  rw [map_smul,vector W i.ne',smul_inv_smul₀ i.ne']
  unfold v
  rw [ContinuousLinearEquiv.symm_apply_apply,l.mfderiv]
  change (1:ℝ) • mulInvariantVectorField (∑ i, a i • V i) (γ s) = _
  rw [one_smul]

omit [I.Boundaryless]
omit [LieGroup I ∞ X] in
theorem Atlas.rate_pos (h : Atlas V W F ρ C) : 0 < rate V C := by
  have := h.large
  unfold rate
  positivity

theorem Atlas.path (h : Atlas V W F ρ C) (i : 0 < r) (j : r < ρ)
    (b : Travel V x y t) (e : F r u = x) (q : ‖u‖ + C * (rate V C * r) * t < ρ) :
    ∃ v, F r v = y ∧ ‖v‖ ≤ ‖u‖ + C*(rate V C*r)*t := by
  have l := h.rate_pos
  have _p := h.large
  induction b generalizing u with
  | @join x y z s t a b d f =>
    rw [mul_add,← add_assoc] at q ⊢
    obtain ⟨v,g,k⟩ :=
      d e (by linarith [mul_nonneg (show 0 ≤ C*(rate V C*r) by positivity) b.nonneg])
    obtain ⟨w,p,m⟩ := f g ((add_le_add k le_rfl).trans_lt q)
    exact ⟨w,p,m.trans (add_le_add k le_rfl)⟩
  | @arc t γ p c a =>
    apply cover_path W i.ne' (h.chart _ i j) p (by positivity) c e q
    intro s hs
    obtain ⟨a,k,m⟩ := a s hs
    exact ⟨HasMFDerivAt.mdifferentiableAt m,h.speed i j k m⟩

theorem Atlas.ball (h : Atlas V W F ρ C) (i : 0 < r) (j : r < ρ)
    (D : ControlDistance V) (q : C * (rate V C * r) * t ≤ ρ / 2) :
    Metric.ball 1 t ⊆ F r '' closedBall 0 (ρ/2) := by
  intro x hx
  obtain ⟨w,b,_,g⟩ := (D 1 x).exists_between (by rw [dist_comm]; exact mem_ball.mp hx)
  have l := h.rate_pos
  have _p := h.large
  have a : ‖(0:E)‖ + C*(rate V C*r)*w ≤ ρ/2 := by
    rw [norm_zero,zero_add]
    exact (mul_le_mul_of_nonneg_left g.le (by positivity)).trans q
  obtain ⟨v,e,k⟩ := h.path i j b (h.chart _ i j).center (a.trans_lt (half_lt_self h.pos))
  exact ⟨v,by simpa using k.trans a,e⟩


end Blow
end
end LiYau.Horizontal
