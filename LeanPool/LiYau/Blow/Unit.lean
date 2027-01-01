/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.LeafCompare
public import LeanPool.LiYau.Balanced.Combine

/-! # Packing products of unit-speed radical paths into the normal chart -/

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

/-- Endpoints reachable from the identity in unit time along curves tangent to the
kernel distribution of `q` with speed at most one. -/
def steps (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X] [ChartedSpace H X] [Group X]
    (q : E →L[ℝ] D₀) : Set X :=
  {x | ∃ γ : ℝ → X, γ 0 = 1 ∧ γ 1 = x ∧ ContinuousOn γ (Icc 0 1) ∧
    ∀ s ∈ Ioo 0 1, Tangent I q γ s 1 1}

include b₀ stable h

theorem Leaves.unit (i : 0 < r) (l : r < ρ)
    (a : x ∈ steps I X q) (e : F r u = y)
    (d : ‖u‖ + C * (C * r) < ρ) :
    ∃ v, F r v = y*x ∧ C₀ v = C₀ u ∧ ‖v‖ ≤ ‖u‖ + C * (C * r) := by
  obtain ⟨γ,p,t,c,g⟩ := a
  let G := fun s => y * γ s
  have b := h.chart _ i l
  have hc := h.large
  have k : ContinuousOn G (Icc 0 1) :=
    (contMDiff_mul_left (I:=I) (n:=∞) (a:=y)).continuous.comp_continuousOn c
  obtain ⟨v,j₁,j₂,j₃⟩ := b.path i.ne' b₀ stable zero_le_one
    (by positivity : 0 ≤ C*r) k (u:=u) (by simp [G,p,e]) (by simpa using d) (by
      intro s hs
      obtain ⟨m,w,n,z,o⟩ := g s hs
      have f : Body I γ s ((1:ℝ →L[ℝ] ℝ).smulRight w) := by
        refine ⟨m,fun v => ?_⟩
        let derivative : ℝ →L[ℝ] TangentSpace I (γ s) := mfderiv 𝓘(ℝ, ℝ) I γ s
        have unitVelocity : derivative 1 = mulInvariantVectorField ((T).symm w) (γ s) := by
          have one_apply : (1 : Op) w = w := rfl
          rw [one_apply] at o
          exact o
        have velocity : derivative v = v • derivative 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        change derivative v = _
        rw [velocity, unitVelocity]
        change v • mulInvariantVectorField ((T).symm w) (γ s) =
          mulInvariantVectorField ((T).symm (v • w)) (γ s)
        rw [map_smul]
        exact (congrFun (mulInvariantVectorField_smul _ _) _).symm
      have T₀ : Body I (fun _ : ℝ => y) s 0 := body_const s y
      have H := T₀.mul f
      rw [ContinuousLinearMap.comp_zero,zero_add] at H
      refine ⟨H.1,r • W.normalized N r w,?_,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos i,mul_comm C]
        exact mul_le_mul_of_nonneg_left (((W.normalized N r).le_opNorm _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) n).trans (h.bound _ i l))) i.le
      · rw [map_smul,vector W i.ne',smul_inv_smul₀ i.ne']
        exact z
      rw [map_smul,vector W i.ne',smul_inv_smul₀ i.ne']
      simpa using! H.2 (1:ℝ))
  rw [mul_one] at j₃
  change r⁻¹ • C₀ v = r⁻¹ • C₀ u at j₂
  exact ⟨v,by simpa [G,t] using j₁,smul_right_injective _ (inv_ne_zero i.ne') j₂,j₃⟩

theorem Leaves.word (i : 0 < r) (l : r < ρ) (xs : List X)
    (k : ∀ x ∈ xs, x ∈ steps I X q)
    (d : C * (C * r) * xs.length < ρ) :
    ∃ v, F r v = xs.prod ∧ C₀ v = 0 ∧ ‖v‖ ≤ C * (C * r)*xs.length := by
  have hc := h.large
  induction xs using List.reverseRecOn with
  | nil => exact ⟨0,(h.chart _ i l).center,map_zero _,by simp⟩
  | append_singleton xs x ih =>
    rw [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at d ⊢
    have costNonnegative : 0 ≤ C * (C * r) := by positivity
    obtain ⟨u,e,g,p⟩ := ih (fun y j => k y (by simp [j])) (by nlinarith)
    obtain ⟨v,j,b,a⟩ := h.unit b₀ stable i l (k x (by simp)) e (by linarith)
    rw [List.prod_append,List.prod_singleton]
    exact ⟨v,j,b.trans g,a.trans (add_le_add p le_rfl)⟩

end Blow
end
end LiYau.Horizontal
