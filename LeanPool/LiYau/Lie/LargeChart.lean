/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LargeLift
public import LeanPool.LiYau.Lie.LargeAttain

/-! # Uniform charts with horizontal cost and derivative bounds -/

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


/-- A family of normalized charts with derivative and travel bounds at large scales. -/
structure Atlas (W : Weights (layers V N)) (F : ℝ → E → X) (ρ C : ℝ) : Prop where
  pos : 0 < ρ
  large : 1 ≤ C
  chart : ∀ r : ℝ, 0 < r → r < ρ → Chart I (F r) (scale W r) ρ
  cost : ∀ r : ℝ, 0 < r → r < ρ → ∀ u, ‖u‖ < ρ → ∃ t ≤ C*r⁻¹, Travel V 1 (F r u) t
  bound : ∀ r : ℝ, 0 < r → r < ρ → ‖W.normalized N r‖ ≤ C

theorem atlas [IsTopologicalGroup X] (nil : tower V (N + 1) = ⊥) (gen : Generates V) :
    ∃ F ρ C, Atlas W F ρ C := by
  obtain ⟨F,J,M,h,e,c,q,l⟩ := attainable_identity (W:=W) nil gen
  have b : ∀ᶠ z : ℝ × E in 𝓝 (0,0), ‖J z-1‖ < 1/8 :=
    (h.diff.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [e]))
  let C := 1+c+‖W.normalized N 0‖
  have a : ∀ᶠ r in 𝓝 (0:ℝ), ‖W.normalized N r‖ < C :=
    ((W.normalized_continuous N).norm.tendsto 0).eventually (gt_mem_nhds
      (by unfold C;linarith))
  have s := (continuousAt_fst (p:=((0:ℝ),(0:E)))).eventually (h.center.and a)
  obtain ⟨ρ,p,k⟩ := Metric.mem_nhds_iff.mp (s.and (b.and (h.law.and l)))
  have g (r : ℝ) (i : 0 < r) (j : r < ρ) (u : E) (y : ‖u‖ < ρ) :
      (r,u) ∈ ball ((0:ℝ),(0:E)) ρ := by
    simpa [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos i] using And.intro j y
  have z : ‖(0:E)‖ < ρ := by simpa
  refine ⟨F,ρ,C,p,by unfold C; linarith [norm_nonneg (W.normalized N 0)],?_,?_,?_⟩
  · intro r i j
    refine ⟨(k (g r i j _ z)).1.1,h.regular r,fun u y => ?_⟩
    obtain ⟨_,x,m,_⟩ := k (g r i j u y)
    exact ⟨_,x,(m i.ne').1⟩
  · intro r i j u y
    obtain ⟨t,t₀,t₁⟩ := (k (g r i j u y)).2.2.2 i
    exact ⟨t,t₀.trans (mul_le_mul_of_nonneg_right
      (by unfold C;linarith [norm_nonneg (W.normalized N 0)]) (by positivity)),t₁⟩
  exact fun r i j => (k (g r i j _ z)).1.2.le

/-- The path speed bound from the linear chart cost and generator norms. -/
def rate (V : ι → GroupLieAlgebra I X) (C : ℝ) := 1+C*(∑ i, ‖T (V i)‖)

variable {W : Weights (layers V N)}

omit [I.Boundaryless] in
theorem Atlas.speed (h : Atlas W F ρ C) (i : 0 < r) (j : r < ρ)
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

end Large
end Horizontal
end
end LiYau
