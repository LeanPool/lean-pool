/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalHeatPairTypes
public import LeanPool.C187.C187ClosedFormExports
public import LeanPool.C187.C187CompactResolventHeat

/-! The exact trapped heat on a physical weak eigenvector. -/

@[expose] public section

open scoped InnerProductSpace NNReal

namespace C187.PassB

variable {N M : ℕ} {ωx ωy g s E : ℝ}

local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- A normalized physical weak eigenvector has positive shifted energy and
evolves under the exact trapped heat by its physical eigenvalue. -/
theorem physicalCompactHeat_apply_weakEigenvector {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w)
    {A : G →L[ℝ] G →L[ℝ] ℝ} {T : State →L[ℝ] G} {R : Op}
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy g w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    {ψ : State} (hψDom : ψ ∈ physicalFormDomain ωx ωy w) (hψNorm : ‖ψ‖ = 1)
    (hEigen : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w ψ v = E * ⟪ψ, v⟫_ℝ) :
    0 < E + s ∧ ∀ t : ℝ≥0,
      @physicalCompactHeat N M R hPos hCompact s t ψ =
        Real.exp (-(t : ℝ) * E) • ψ := by
  obtain ⟨θ, hθ⟩ := @exists_oscillatorHilbertState_eq N M ωx ωy w hrel ψ hψDom
  have hProj (f : State) : J (T f) = R f :=
    (congrArg (fun Q : Op => Q f) hR).symm
  have hPair (f : State) : ⟪f, ψ⟫_ℝ = (E + s) * ⟪ψ, R f⟫_ℝ := by
    have hRf : R f ∈ physicalFormDomain ωx ωy w :=
      hProj f ▸ @oscillatorHilbertState_mem_formDomain N M ωx ωy w hrel (T f)
    calc
      _ = ⟪f, J θ⟫_ℝ := congrArg (fun v : State => ⟪f, v⟫_ℝ) hθ.symm
      _ = A (T f) θ := (hT f θ).symm
      _ = physicalForm ωx ωy g w (J (T f)) (J θ) + s * ⟪J (T f), J θ⟫_ℝ :=
        hA (T f) θ
      _ = physicalForm ωx ωy g w (R f) ψ + s * ⟪R f, ψ⟫_ℝ := by
        rw [hProj f, hθ]
      _ = physicalForm ωx ωy g w ψ (R f) + s * ⟪ψ, R f⟫_ℝ :=
        congrArg₂ (· + ·) (symmetric_nativePhysicalForm ωx ωy g w (R f) ψ)
          (congrArg (s * ·) (real_inner_comm ψ (R f)))
      _ = _ := by rw [hEigen (R f) hRf, add_mul]
  have hMass := hPair ψ
  rw [real_inner_self_eq_norm_sq, hψNorm, one_pow] at hMass
  have hDiag : 0 ≤ ⟪ψ, R ψ⟫_ℝ := hPos.re_inner_nonneg_right ψ
  have hShift : 0 < E + s := by
    apply lt_of_not_ge
    intro hnonpos
    have hproduct := mul_nonpos_of_nonpos_of_nonneg hnonpos hDiag
    rw [← hMass] at hproduct
    exact (not_le_of_gt zero_lt_one) hproduct
  have hEig : R ψ = (E + s)⁻¹ • ψ := by
    apply ext_inner_left ℝ
    intro f
    rw [real_inner_smul_right]
    have hTranspose : ⟪ψ, R f⟫_ℝ = ⟪f, R ψ⟫_ℝ :=
      (real_inner_comm (R f) ψ).trans (hPos.inner_left_eq_inner_right f ψ)
    have hScaled := (hPair f).trans (congrArg ((E + s) * ·) hTranspose)
    calc
      _ = (E + s)⁻¹ * ((E + s) * ⟪f, R ψ⟫_ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hShift.ne', one_mul]
      _ = _ := congrArg ((E + s)⁻¹ * ·) hScaled.symm
  refine ⟨hShift, fun t => ?_⟩
  change @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t ψ =
    Real.exp (-(t : ℝ) * E) • ψ
  calc
    _ = Real.exp (-((t : ℝ) * (((E + s)⁻¹)⁻¹ - s))) • ψ :=
      @compactResolventHeat_apply_positive_eigenvector State _ _ _
        R hCompact hPos.isSymmetric s t (E + s)⁻¹ (inv_pos.mpr hShift) ψ hEig
    _ = _ := congrArg (fun p : ℝ => Real.exp p • ψ) (by
      rw [inv_inv, add_sub_cancel_right, neg_mul])

end C187.PassB
