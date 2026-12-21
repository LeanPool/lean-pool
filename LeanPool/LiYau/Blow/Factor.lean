/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Unit

/-! # Local factorization into unit radical paths and bounded rotations -/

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
omit [Fintype ι]
open Large (body_comp field_inj cast_field)

variable {Z : Subgroup X} {U₀ : Set X} {M₀ : ℝ}
variable (b₀ : ∀ x, q (j x) = x) (stable : ∀ g : X, ∀ w, q w = 0 → q (Ad I g w) = 0)
variable (bd : ∀ x ∈ Z, ‖Ad I x‖ ≤ M₀)

include stable bd
omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem steps_of_chart {J : E → Op} (i : P 0 = 1) (c : ContMDiff 𝓘(ℝ, E) I 1 P)
    (d : Continuous J) (e : ∀ v, Body I P v (J v)) (m : ∀ v w, q (J v w) = 0) :
    ∀ᶠ u in 𝓝 (0:E), ∀ g ∈ Z, g*P u*g⁻¹ ∈ steps I X q := by
  let D := ‖J 0‖ + 1
  obtain ⟨δ,p,k⟩ := Metric.mem_nhds_iff.mp
    ((d.norm.tendsto 0).eventually (gt_mem_nhds (show ‖J 0‖ < D by unfold D;linarith)))
  have l : ∀ᶠ u in 𝓝 (0:E), |M₀| *(D*‖u‖) < 1 :=
    ((show Continuous (fun u : E => |M₀| *(D*‖u‖)) by fun_prop).tendsto 0).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [l,ball_mem_nhds (0:E) p] with u a b g j
  let F (v : E) := Horizontal.conjugate g (P v)
  let φ (s : ℝ) := s • u
  have t : Continuous F := (conjugate_diff (I:=I) g).continuous.comp c.continuous
  refine ⟨F ∘ φ,by simp [F,φ,Horizontal.conjugate,i],by simp [φ];rfl,
    (t.comp (show Continuous φ by unfold φ;fun_prop)).continuousOn,fun s hs => ?_⟩
  have z : ‖J (φ s)‖ < D := by
    apply k
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans_lt (by simpa using b)
  have f : HasDerivAt φ u s := by simpa [φ] using (hasDerivAt_id' s).smul_const u
  have H := body_comp ((e (φ s)).conjugate g) f.hasFDerivAt
  refine ⟨H.1,Ad I g (J (φ s) u),?_,stable g _ (m _ _),?_⟩
  · have y := ((Ad I g).le_opNorm _).trans
      (mul_le_mul ((bd g j).trans (le_abs_self _)) (((J (φ s)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right z.le (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _))
    exact y.trans a.le
  have w := H.2 (1:ℝ)
  change _ = mulInvariantVectorField ((T).symm (Ad I g (J (φ s) ((1:ℝ) • u)))) _ at w
  rw [one_smul] at w
  exact w

include b₀

theorem small (o : U₀ ∈ 𝓝 (1 : X))
    (l : ∀ v γ, Line ((T).symm (j v)) γ → ∀ t, γ t ∈ Z) :
    ∃ δ > 0, Balanced.Small (steps I X q) Z U₀ δ := by
  obtain ⟨P,J,i,c,d,e,h,_,m⟩ := short (I:=I) (X:=X) (S:=LinearMap.ker q.toLinearMap)
    (Z:=⊤) (normal q j) stable (fun v => by
      change q (normal q j v) = 0
      rw [normal_apply,map_sub,b₀,sub_self]) (fun _ _ _ _ => by trivial)
  obtain ⟨G,K,y,p,_,k,t,z,_⟩ := short (I:=I) (X:=X) (S:=⊤) (Z:=Z) (j.comp q)
    (fun _ _ _ => by trivial) (fun _ => by trivial) (fun v => l (q v))
  let F (v) := P v * G v
  have f : F 0 = 1 := by simp [F,i,y]
  have a : Body I F 0 1 := by
    have g := (h 0).mul (t 0)
    rw [y,inv_one,Ad_one,e,k] at g
    have r : (ContinuousLinearMap.id ℝ E).comp (normal q j) + j.comp q = 1 :=
      sub_add_cancel _ _
    rwa [r] at g
  obtain ⟨Q,w,r⟩ := Large.section_at (P:=F) ((c.mul p) 0) a (fun _ _ e => e)
  rw [f] at w r
  have s := r.self_of_nhds.2.continuousAt.tendsto
  rw [w] at s
  have g := p.continuous.tendsto 0
  rw [y] at g
  obtain ⟨δ,j,v⟩ := Metric.mem_nhds_iff.mp (r.and (s.eventually ((g.eventually o).and
    (steps_of_chart stable bd i c d h m))))
  exact ⟨δ,j,fun x a => by
    obtain ⟨⟨b,_⟩,e,l⟩ := v (mem_ball.mpr a)
    exact ⟨P (Q x),G (Q x),b.symm,z _,e,l⟩⟩

end Blow
end
end LiYau.Horizontal
