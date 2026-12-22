/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.LeafLift

/-! # Comparison at two scales on a single transverse slice -/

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
theorem Leaves.compare (h : Leaves V W q j C₀ F ρ C)
    (b₀ : ∀ x, q (j x) = x) (stable : ∀ g : X, ∀ w, q w = 0 → q (Ad I g w) = 0)
    (n₁ : C₀ v₁ = 0) (n₂ : C₀ v₂ = 0) (i : 0 < r) (hr : r < ρ)
    (p : 0 < D) (q : D*r < ρ) (u₁ : v₁ ∈ closedBall 0 (ρ/2))
    (u₂ : v₂ ∈ closedBall 0 (ρ/2))
    (b : C*C*‖scale W D⁻¹‖*dist v₂ v₁ < ρ) :
    ∃ t ≤ C*(D*r)⁻¹, Travel V 1 ((F r v₁)⁻¹ * F r v₂) t := by
  let φ := fun s : ℝ => s • (v₂-v₁) + v₁
  let x := (F r v₁)⁻¹
  let γ := fun s => x*F r (φ s)
  let M := ‖scale W D⁻¹‖ * (C*dist v₂ v₁)
  have hc := h.large
  have f := h.chart _ i hr
  have a : Continuous (F r) := continuous_iff_continuousAt.mpr fun _ => (f.smooth _).continuousAt
  have c : Continuous γ := (contMDiff_mul_left (I:=I) (n:=∞) (a:=x)).continuous.comp
    (a.comp (by unfold φ; fun_prop))
  have g : 0 < D*r := by positivity
  have L := h.chart _ g q
  have e : F (D*r) 0 = γ 0 := by simp [γ,φ,x,L.center]
  have z : ‖(0:E)‖ + C*M*1 < ρ := by unfold M;rw [norm_zero];linarith
  obtain ⟨v,l,_,w⟩ := L.path g.ne' b₀ stable zero_le_one
    (by unfold M; positivity : 0 ≤ M) c.continuousOn e z (by
      intro s hs
      have m : φ s ∈ closedBall 0 (ρ/2) := by
        have a := (convex_closedBall (0:E) (ρ/2)) u₁ u₂
          (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel _ _)
        rw [show φ s = (1-s) • v₁ + s • v₂ by unfold φ;rw [sub_smul,smul_sub,one_smul];abel]
        exact a
      have r₀ : ‖φ s‖ < ρ := (show ‖φ s‖ ≤ ρ/2 by simpa using m).trans_lt (half_lt_self h.pos)
      obtain ⟨B,A,d,u,k,l⟩ := f.bounds _ r₀
      have m₀ : B (v₂-v₁) = scale W r (A (v₂-v₁)) := by
        have a := DFunLike.congr_fun l (v₂-v₁)
        change B (v₂-v₁) + j (r⁻¹ • C₀ (v₂-v₁)) = _ at a
        simpa only [map_sub,n₁,n₂,sub_self,smul_zero,map_zero,add_zero] using! a
      have y : HasDerivAt φ (v₂-v₁) s := by
        simpa [φ] using ((hasDerivAt_id' s).smul_const (v₂-v₁)).add_const v₁
      have H₀ : Body I (fun _ : ℝ => x) s 0 := body_const s x
      have H := H₀.mul (body_comp (φ:=φ) (z:=s) d y.hasFDerivAt)
      rw [ContinuousLinearMap.comp_zero,zero_add] at H
      refine ⟨H.1,scale W D⁻¹ (A (v₂-v₁)),?_,?_⟩
      · exact ((scale W D⁻¹).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (by rw [dist_eq_norm];exact (k _).2) (norm_nonneg _))
      have E : D*r*D⁻¹ = r := by field_simp
      rw [scale_mul,E]
      have j₀ := u (v₂-v₁)
      rw [m₀] at j₀
      refine ⟨j₀,?_⟩
      have J := H.2 (1:ℝ)
      change _ = mulInvariantVectorField ((T).symm
        (B ((1:ℝ) • (v₂-v₁)))) (γ s) at J
      rw [one_smul,m₀] at J
      exact J)
  have y := h.cost _ g q v (w.trans_lt z)
  rwa [l,show γ 1 = (F r v₁)⁻¹ * F r v₂ by simp [γ,φ,x]] at y

end Blow
end
end LiYau.Horizontal
