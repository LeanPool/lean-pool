/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoGroundRayBranch

/-! # Ground projection -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

/-- A form-commuting orthogonal projection with a nonzero projection of the
ground vector fixes the unique physical minimizing ray. -/
theorem ground_fixed_of_form_projection {N M : ℕ} {ωx ωy g E : ℝ}
    {w : KatoPlane → ℝ} {ψ : ConfigurationL2 N M}
    (hψ : IsGappedPhysicalGroundState ωx ωy g w E ψ)
    (P : ConfigurationL2 N M →ₗ[ℝ] ConfigurationL2 N M)
    (hdom : ∀ v ∈ physicalFormDomain ωx ωy w, P v ∈ physicalFormDomain ωx ωy w)
    (hP : ∀ v, P (P v) = P v)
    (hadj : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hcomm : ∀ u ∈ physicalFormDomain ωx ωy w, ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w (P u) v = physicalForm ωx ωy g w u (P v))
    (hNZ : P ψ ≠ 0) :
    P ψ = ψ := by
  have hm := hdom ψ hψ.1
  have henergy : physicalForm ωx ωy g w (P ψ) (P ψ) = E * ‖P ψ‖ ^ 2 := by
    have hi := hadj ψ (P ψ)
    rw [hP, real_inner_self_eq_norm_sq] at hi
    rw [hcomm ψ hψ.1 (P ψ) hm, hP, hψ.2.2.1 (P ψ) hm, ← hi]
  obtain ⟨c, hc⟩ := (hψ.2.2.2.2.1 (P ψ) hm).mp henergy
  have hfixed : P ψ = c • P ψ := by
    calc
      P ψ = P (P ψ) := (hP ψ).symm
      _ = P (c • ψ) := congrArg P hc
      _ = c • P ψ := P.map_smul c ψ
  have hsub : (1 - c) • P ψ = 0 := by rw [sub_smul, one_smul, ← hfixed, sub_self]
  have hc' : c = 1 := by
    have hz : 1 - c = 0 := (smul_eq_zero.mp hsub).resolve_right hNZ
    linarith
  simpa [hc'] using hc

end C187.PassB
