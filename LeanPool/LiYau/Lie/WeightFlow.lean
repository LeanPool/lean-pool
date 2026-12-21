/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LocalFlow

/-! # Uniform adjoint transport in rescaled coordinates -/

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
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable (W : Weights (adLayer V))

omit [Fintype ι]
open NormedSpace
variable {n : ℕ}

theorem intertwines (b : T v ∈ U n) (p : r ≠ 0) :
    bracketOp v * W.scale r =
      W.scale r * ((r^(n+1))⁻¹ • W.rescale (bracketOp v) (n+1) r) := by
  have j := layer_bracket _ _ b
  rw [ContinuousLinearEquiv.symm_apply_apply] at j
  rw [W.rescale_eq j p,inv_smul_smul₀ (pow_ne_zero _ p)]
  ext y
  exact (W.cancel p _).symm

theorem Flow.transport (h : Flow v γ) (b : T v ∈ U n) :
    ∀ᶠ z : ℝ in 𝓝 0, ∀ r : ℝ, r ≠ 0 → ∀ u : ℝ, z = r^(n+1)*u →
      Ad I (γ z) * W.scale r =
        W.scale r * exp (u • W.rescale (bracketOp v) (n+1) r) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨δ,p,k⟩ := Metric.mem_nhds_iff.mp h.2
  filter_upwards [ball_mem_nhds (0:ℝ) p] with z hz
  intro r hr u j
  have l := transport_exp (f:=Ad I ∘ γ) (convex_ball (0:ℝ) δ) isOpen_ball
    (mem_ball_self p) hz (intertwines W b hr)
    (by rw [Function.comp_apply,h.1,Ad_one];rfl)
    (fun s i => derivative_Ad _ (k i))
  have a : z * (r^(n+1))⁻¹ = u :=
    by rw [j,mul_comm (r^(n+1)),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [smul_smul,a] at l
  exact l

theorem Flow.transport_inv (h : Flow v γ) (b : T v ∈ U n) :
    ∀ᶠ z : ℝ in 𝓝 0, ∀ r : ℝ, r ≠ 0 → ∀ u : ℝ, z = r^(n+1)*u →
      Ad I (γ z)⁻¹ * W.scale r =
        W.scale r * exp ((-u) • W.rescale (bracketOp v) (n+1) r) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  filter_upwards [h.transport W b] with z l
  intro r hr u j
  have a : Ad I (γ z)⁻¹ * Ad I (γ z) = 1 := by
    ext y
    change Ad I (γ z)⁻¹ (Ad I (γ z) y) = y
    rw [← Ad_mul,inv_mul_cancel,Ad_one]
    rfl
  have q := congrArg (Ad I (γ z)⁻¹ * ·) (l r hr u j)
  rw [← mul_assoc,a,one_mul] at q
  let B := u • W.rescale (bracketOp v) (n+1) r
  have e : exp B * exp (-B) = 1 := by
    rw [← exp_add_of_commute (Commute.neg_right (Commute.refl B)),add_neg_cancel,
      NormedSpace.exp_zero]
  rw [neg_smul]
  exact (show Ad I (γ z)⁻¹ * W.scale r = W.scale r * exp (-B) by
    calc
      _ = Ad I (γ z)⁻¹ * (W.scale r * (exp B * exp (-B))) := by rw [e,mul_one]
      _ = _ := by rw [← mul_assoc (W.scale r),← mul_assoc,← q])

end Weighted
end Horizontal
end
end LiYau
