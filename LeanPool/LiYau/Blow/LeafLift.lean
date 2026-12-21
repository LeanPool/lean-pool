/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Extension

/-! # Lifting controlled paths in the radical alone -/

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

/-- A curve velocity with a bounded lift through `L` whose image lies in the kernel of `q`. -/
def Tangent (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X] [Group X]
    (q : E →L[ℝ] D₀) (γ : ℝ → X) (s : ℝ) (L : Op) (C : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℝ) I γ s ∧
  ∃ v : E, ‖v‖ ≤ C ∧ q (L v) = 0 ∧ mfderiv 𝓘(ℝ, ℝ) I γ s (1:ℝ) =
    mulInvariantVectorField ((tangentSpaceCastModel I (1:X)).symm (L v)) (γ s)

omit [I.Boundaryless] in
theorem lift_tangent (hd : 0 ≤ D) (p : r ≠ 0)
    (k : Body I P₀ (Q (γ s)) A)
    (j : ∀ v, q (A v) = 0 → C₀ v = 0)
    (o : C₀ (Q (γ s)) = C₀ v₀ → ∃ B, Good D B ∧ A = scale W r * B)
    (l : MDifferentiableAt I 𝓘(ℝ, E) Q (γ s)) (e : P₀ ∘ (Q ∘ γ) =ᶠ[𝓝 s] γ)
    (b : Tangent I q γ s (scale W r) C) :
    ∃ w, HasDerivAt (Q ∘ γ) w s ∧ C₀ w = 0 ∧
      (C₀ (Q (γ s)) = C₀ v₀ → ‖w‖ ≤ D * C) := by
  obtain ⟨d,v,hv,z,he⟩ := b
  obtain ⟨w, derivative, f⟩ := Large.lift_velocity k l d e he
  refine ⟨w, derivative, j _ (f ▸ z), fun i => ?_⟩
  obtain ⟨B,h,rfl⟩ := o i
  have y := congrArg (scale W r⁻¹) f
  change _ = scale W r⁻¹ (scale W r (B w)) at y
  rw [cancel' W p,cancel' W p] at y
  apply (h _).1.trans
  rw [← y]
  exact mul_le_mul_of_nonneg_left hv hd

theorem Leaf.path (p : r ≠ 0) (h : Leaf I q j P (scale W r) C₀ ρ D)
    (b : ∀ x, q (j x) = x) (stable : ∀ g : X, ∀ w, q w = 0 → q (Ad I g w) = 0)
    (ht : 0 ≤ t) (m : 0 ≤ C) (c : ContinuousOn γ (Icc 0 t)) (i : P u = γ 0)
    (v : ‖u‖ + D * C * t < ρ) (o : ∀ s ∈ Ioo 0 t, Tangent I q γ s (scale W r) C) :
    ∃ w, P w = γ t ∧ C₀ w = C₀ u ∧ ‖w‖ ≤ ‖u‖ + D * C * t := by
  have hd := h.nonneg
  apply continue_slice ht (by positivity) c
    (continuous_iff_continuousAt.mpr fun x => (h.smooth x).continuousAt) i v C₀
  intro w hw
  obtain ⟨G,y,n,l,k⟩ := h.extend b stable hw
  obtain ⟨A,u,_,j⟩ := k.self_of_nhds
  obtain ⟨B,g,rfl⟩ := j rfl
  obtain ⟨Q,a,t⟩ := Large.section_at n u (injective W p g)
  rw [y] at a t
  have f := t.self_of_nhds.2.continuousAt.tendsto
  rw [a] at f
  refine ⟨Q,a,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr t,f.eventually k] with x hx hy
  refine ⟨fun i => (l _ i).symm.trans hx.self_of_nhds.1,hx.self_of_nhds.2.continuousAt,?_⟩
  intro s hs he
  subst x
  obtain ⟨A,u,d,z⟩ := hy
  exact lift_tangent hd p u d z hx.self_of_nhds.2
    (((o s hs).1.continuousAt.eventually hx).mono fun _ h₀ => h₀.1) (o s hs)

end Blow
end
end LiYau.Horizontal
