/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Short
public import LeanPool.LiYau.PathSlice

/-! # Local completion of a radical chart and detection of transverse velocity -/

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

omit [LieGroup I ∞ X] [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem detect {J : E → (Op)} (i : ∀ x, q (j x) = x)
    (e : J 0 = 1) (c : Continuous J) :
    ∀ᶠ u in 𝓝 (0:E), ∀ v, q (J u (j v)) = 0 → v = 0 := by
  let G (u : E) := q.comp ((J u).comp j)
  have f : Continuous G := continuous_const.clm_comp (c.clm_comp continuous_const)
  have a : G 0 = 1 := by ext v;unfold G;rw [e];exact i _
  filter_upwards [((f.sub continuous_const).norm.tendsto 0).eventually
    (gt_mem_nhds (by simp [a] : ‖G 0 - 1‖ < 1/8))] with u h v d
  have b := (Large.almost_id h v).1
  change G u v = 0 at d
  rw [d,norm_zero,mul_zero] at b
  exact norm_le_zero_iff.mp b

theorem Leaf.extend (h : Leaf I q j P (scale W r) C₀ ρ D)
    (b : ∀ x, q (j x) = x) (stable : ∀ g : X, ∀ w, q w = 0 → q (Ad I g w) = 0)
    (a : ‖v₀‖ < ρ) :
    ∃ P₀ : E → X, P₀ v₀ = P v₀ ∧ ContMDiffAt 𝓘(ℝ,E) I 1 P₀ v₀ ∧
      (∀ w, C₀ w = C₀ v₀ → P₀ w = P w) ∧
      ∀ᶠ w in 𝓝 v₀, ∃ A : Op, Body I P₀ w A ∧
        (∀ v, q (A v) = 0 → C₀ v = 0) ∧
        (C₀ w = C₀ v₀ → ∃ B, Good D B ∧ A = scale W r * B) := by
  obtain ⟨G,J,i,c,d,e,t⟩ := transverse I X
  let φ (w : E) := j (C₀ w - C₀ v₀)
  have y (w) (m : C₀ w = C₀ v₀) : φ w = 0 := by simp [φ,m]
  have z (w) : HasFDerivAt φ (j.comp C₀) w :=
    j.hasFDerivAt.comp w (C₀.hasFDerivAt.sub_const _)
  have g : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) 1 φ :=
    (j.contDiff.comp (C₀.contDiff.sub contDiff_const)).contMDiff
  let F (w) := P w * G (φ w)
  have l (w) (m : C₀ w = C₀ v₀) : F w = P w := by simp [F,y w m,i]
  refine ⟨F,l _ rfl,(h.smooth _).mul ((c.comp g) _),l,?_⟩
  have o := (g.continuous.tendsto v₀)
  rw [y _ rfl] at o
  filter_upwards [o.eventually (detect b e d),(continuousAt_id (x:=v₀)).norm.eventually
    (gt_mem_nhds a)] with w m n
  obtain ⟨B,A,u,k,j₁,j₂⟩ := h.bounds _ n
  refine ⟨_,u.mul (body_comp (t (φ w)) (z w)),fun v x => ?_,fun r₀ => ?_⟩
  · change q (Ad I (G (φ w))⁻¹ (B v) + J (φ w) (j (C₀ v))) = 0 at x
    rw [map_add,stable _ _ (k _),zero_add] at x
    exact m _ x
  refine ⟨A,j₁,?_⟩
  simp only [id_eq,y w r₀,i,inv_one,Ad_one,e]
  exact j₂

end Blow
end
end LiYau.Horizontal
