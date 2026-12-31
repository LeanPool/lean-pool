/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Green.LabelIdempotents

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of group theory (textbook or folklore).

This file: Central projections of a group algebra act as orthogonal projections; convolution
contracts. -/

@[expose] public section

namespace GRH

variable {G V} [Group G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {e : MonoidAlgebra ℂ G}

omit [Fintype G] in
/-- A central idempotent e of ℂ[G] acts self-adjointly, B(ex, y) = B(x, ey), for every
G-invariant form B on V that is linear in y and semilinear in x for σ⁻¹ ∘ conj ∘ σ, σ a
field automorphism of ℂ. -/
lemma IsCentralProj.self_adjoint [Finite G] (ρ : Representation ℂ G V) (he : IsCentralProj e)
    (σ : ℂ ≃+* ℂ)
    (B : V →ₛₗ[(.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ) : ℂ →+* ℂ)] V →ₗ[ℂ] ℂ) (hρ : ∀ s x y, B (ρ s x)
    (ρ s y) = B x y) x y : B (ρ.asAlgebraHom e x) y = B x (ρ.asAlgebraHom e y) := by
  let := Fintype.ofFinite G
  simpa [asAlgebraHom_eq_sum] using Fintype.sum_equiv (.inv G) _ _
    (by simp [← hρ · x, ← by simpa using (he.map σ).isChar.apply_inv])

/-- Convolution with a central self-adjoint idempotent e of ℂ[G], along a homomorphism φ : G → H
of finite groups, is a contraction of ℓ²(H, V): ∑_s ‖∑_t e(t) f(φ(t)⁻¹ s)‖² ≤ ∑_s ‖f(s)‖². -/
lemma IsCentralProj.sum_norm_conv_le (he : IsCentralProj e) {H} [Group H] [Fintype H] (φ : G →* H)
    (f : H → V) : ∑ s, ‖∑ t, e.coeff t • f ((φ t)⁻¹ * s)‖ ^ 2 ≤ ∑ s, ‖f s‖ ^ 2 := by
  let L t := LinearIsometryEquiv.piLpCongrLeft 2 ℂ V (.mulLeft (φ t))
  choose K _ h using LinearMap.isSymmetricProjection_iff_eq_coe_starProjection.1 ⟨he.1.map _,
    he.self_adjoint ⟨⟨(L · |>.toLinearEquiv.toLinearMap), by aesop⟩, by
    aesop⟩ 1 (innerₛₗ ℂ) (L · |>.inner_map_map)⟩
  simpa (disch := positivity) [PiLp.norm_eq_of_L2, asAlgebraHom_eq_sum, L] using
    congr(‖$h (.toLp 2 f)‖).trans_le (K.norm_starProjection_apply_le _)

end GRH
