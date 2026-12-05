/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic

/-!
# C187 Pass B, Lemma 3: propagation of the quadratic remainder

This module transfers norm expansions of the energy, the L² eigenvector, and the
compact-target semigroup through the eigenvector's semigroup identity.
-/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace C187

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The remainder after the displayed real-parameter affine approximation is quadratic. -/
def HasQuadraticExpansion (u : ℝ → X) (u₀ u₁ : X) : Prop :=
  (fun g => u g - u₀ - g • u₁) =O[𝓝 0] (fun g => g ^ 2)

private theorem square_bigO_id :
    (fun g : ℝ => g ^ 2) =O[𝓝 0] (fun g => g) := by
  apply IsBigO.of_bound'
  have hsmall : ∀ᶠ g : ℝ in 𝓝 0, ‖g‖ < 1 := by
    change {g : ℝ | ‖g‖ < 1} ∈ 𝓝 0
    simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
  filter_upwards [hsmall] with g hg
  rw [norm_pow, pow_two]
  exact mul_le_of_le_one_right (norm_nonneg _) hg.le

private theorem HasQuadraticExpansion.displacement {u : ℝ → X} {u₀ u₁ : X}
    (hu : HasQuadraticExpansion u u₀ u₁) :
    (fun g => u g - u₀) =O[𝓝 0] (fun g => g) := by
  have hlinear : (fun g : ℝ => g • u₁) =O[𝓝 0] (fun g => g) := by
    apply IsBigO.of_bound ‖u₁‖
    exact Eventually.of_forall fun g => by rw [norm_smul, mul_comm]
  exact ((show IsBigO _ _ _ from hu).trans square_bigO_id |>.add hlinear).congr_left
    fun g => sub_add_cancel _ _

private theorem bilinear_bigO (B : X →L[ℝ] Y →L[ℝ] Z)
    {u : ℝ → X} {v : ℝ → Y} {p q : ℝ → ℝ}
    (hu : u =O[𝓝 0] p) (hv : v =O[𝓝 0] q) :
    (fun g => B (u g) (v g)) =O[𝓝 0] (fun g => p g * q g) := by
  obtain ⟨a, ha⟩ := hu.bound
  obtain ⟨b, hb⟩ := hv.bound
  apply IsBigO.of_bound (‖B‖ * (a * b))
  filter_upwards [ha, hb] with g hgu hgv
  calc
    ‖B (u g) (v g)‖ ≤ ‖B (u g)‖ * ‖v g‖ := (B (u g)).le_opNorm _
    _ ≤ (‖B‖ * ‖u g‖) * ‖v g‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ * (‖u g‖ * ‖v g‖) := mul_assoc ..
    _ ≤ ‖B‖ * ((a * ‖p g‖) * (b * ‖q g‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hgu hgv (norm_nonneg _) ((norm_nonneg _).trans hgu)) B.opNorm_nonneg
    _ = ‖B‖ * (a * b) * ‖p g * q g‖ := by rw [norm_mul]; ring

/-- Bounded bilinear pairing propagates a quadratic remainder and the product rule. -/
theorem HasQuadraticExpansion.bilinear {u : ℝ → X} {u₀ u₁ : X}
    {v : ℝ → Y} {v₀ v₁ : Y}
    (hu : HasQuadraticExpansion u u₀ u₁) (hv : HasQuadraticExpansion v v₀ v₁)
    (B : X →L[ℝ] Y →L[ℝ] Z) :
    HasQuadraticExpansion (fun g => B (u g) (v g)) (B u₀ v₀)
      (B u₁ v₀ + B u₀ v₁) := by
  have hu' : (fun g => u g - u₀ - g • u₁) =O[𝓝 0] (fun g => g ^ 2) := hu
  have hv' : (fun g => v g - v₀ - g • v₁) =O[𝓝 0] (fun g => g ^ 2) := hv
  have h₁ := bilinear_bigO B hu' (isBigO_const_const v₀ one_ne_zero (𝓝 (0 : ℝ)))
  have h₂ := bilinear_bigO B (isBigO_const_const u₀ one_ne_zero (𝓝 (0 : ℝ))) hv'
  have h₃ := bilinear_bigO B hu.displacement hv.displacement
  unfold HasQuadraticExpansion
  refine (((h₁.congr_right fun g => mul_one (g ^ 2)).add
    (h₂.congr_right fun g => one_mul (g ^ 2))).add
    (h₃.congr_right fun g => (pow_two g).symm)).congr_left ?_
  intro g
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_add]
  abel

/-- The scalar factor appearing in the ground-state semigroup identity. -/
theorem HasQuadraticExpansion.exp_energy {energy : ℝ → ℝ} {e₀ e₁ : ℝ}
    (h : HasQuadraticExpansion energy e₀ e₁) (t : ℝ) :
    HasQuadraticExpansion (fun g => Real.exp (t * energy g)) (Real.exp (t * e₀))
      (Real.exp (t * e₀) * (t * e₁)) := by
  let δ := fun g => t * (energy g - e₀)
  have hδ : δ =O[𝓝 0] (fun g => g) := h.displacement.const_mul_left t
  have hδlim : Tendsto δ (𝓝 0) (𝓝 0) := hδ.trans_tendsto tendsto_id
  have hδsq : (fun g => δ g ^ 2) =O[𝓝 0] (fun g => g ^ 2) := by
    simpa only [pow_two] using hδ.mul hδ
  have hexp : (fun x => Real.exp x - 1 - x) =O[𝓝 0] (fun x => x ^ 2) := by
    convert Real.exp_sub_sum_range_isBigO_pow 2 using 1
    ext x
    norm_num [Finset.sum_range_succ]
    ring
  have hrem : (fun g => Real.exp (δ g) - 1 - δ g) =O[𝓝 0] (fun g => g ^ 2) :=
    (hexp.comp_tendsto hδlim).trans hδsq
  have henergy : (fun g => energy g - e₀ - g * e₁) =O[𝓝 0] (fun g => g ^ 2) := h
  unfold HasQuadraticExpansion
  refine ((hrem.add (henergy.const_mul_left t)).const_mul_left
    (Real.exp (t * e₀))).congr_left ?_
  intro g
  have he : Real.exp (t * energy g) = Real.exp (t * e₀) * Real.exp (δ g) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [δ]
    ring
  change _ = Real.exp (t * energy g) - _ - g * _
  rw [he]
  dsimp [δ]
  ring

/-- The continuous representative inherits the compact-uniform expansion from the
operator-norm expansion and the L² branch via the positive-time semigroup identity. -/
theorem compact_uniform_ground_branch_expansion {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (energy : ℝ → ℝ) (e₀ e₁ : ℝ)
    (ψ : ℝ → E) (ψ₀ ψ₁ : E) (S : ℝ → E →L[ℝ] C(K, ℝ))
    (S₀ S₁ : E →L[ℝ] C(K, ℝ)) (rep : ℝ → C(K, ℝ))
    (hE : HasQuadraticExpansion energy e₀ e₁)
    (hψ : HasQuadraticExpansion ψ ψ₀ ψ₁) (hS : HasQuadraticExpansion S S₀ S₁)
    (hrep : ∀ᶠ g in 𝓝 0, rep g = Real.exp (t * energy g) • S g (ψ g)) :
    HasQuadraticExpansion rep (Real.exp (t * e₀) • S₀ ψ₀)
      (Real.exp (t * e₀) • (S₁ ψ₀ + S₀ ψ₁ + (t * e₁) • S₀ ψ₀)) := by
  have happlied : HasQuadraticExpansion (fun g => S g (ψ g)) (S₀ ψ₀)
      (S₁ ψ₀ + S₀ ψ₁) := by
    simpa [add_comm] using hψ.bilinear hS (ContinuousLinearMap.apply ℝ C(K, ℝ))
  have hfull := (hE.exp_energy t).bilinear happlied
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] C(K, ℝ) →L[ℝ] C(K, ℝ))
  have hfull' : HasQuadraticExpansion
      (fun g => Real.exp (t * energy g) • S g (ψ g)) (Real.exp (t * e₀) • S₀ ψ₀)
      (Real.exp (t * e₀) • (S₁ ψ₀ + S₀ ψ₁ + (t * e₁) • S₀ ψ₀)) := by
    simpa only [ContinuousLinearMap.lsmul_apply, smul_add, smul_smul, add_left_comm,
      add_comm] using hfull
  unfold HasQuadraticExpansion at hfull' ⊢
  exact hfull'.congr' (hrep.mono fun g hg => by dsimp only; rw [hg]) EventuallyEq.rfl

end C187
