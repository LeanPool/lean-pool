/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactHeatGroundComplement
public import LeanPool.C187.C187SignedOccupationNativeInverse
public import LeanPool.C187.C187KatoGroundRayBranch

/-! Exponential decay of the physical zero-coupling heat after ground subtraction. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace NNReal

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The physical form gap transfers to an actual exponential spectral heat
bound on the orthogonal complement of the native ground ray. -/
theorem native_zero_heat_groundComplement_gap {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    {E₀ r₀ : ℝ} {u : State} (hu : IsGappedPhysicalGroundState ωx ωy 0 w E₀ u)
    (hU : R u = r₀ • u) :
    ∃ Δ > (0 : ℝ), ∀ (t : ℝ≥0) (x : State), ⟪x, u⟫_ℝ = 0 →
      ‖@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t x‖ ≤
        Real.exp (-(t : ℝ) * (E₀ + Δ)) * ‖x‖ := by
  obtain ⟨Δ, hΔ, hGap⟩ := hu.2.2.2.2.2
  have hSpec (r : ℝ) (v : State) (hr : 0 < r) (hn : v ≠ 0) (he : R v = r • v)
      (hOr : ⟪v, u⟫_ℝ = 0) : E₀ + Δ ≤ r⁻¹ - s := by
    let z := T (r⁻¹ • v)
    have hRaw : R (r⁻¹ • v) = v := by rw [map_smul, he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hZ : J z = v := (congrArg (fun M : Op => M (r⁻¹ • v)) hR).symm.trans hRaw
    have hMem := @oscillatorHilbertState_mem_formDomain N M ωx ωy w hrel z
    have hV : v ∈ physicalFormDomain ωx ωy w := hZ ▸ hMem
    let L (k : State) := physicalForm ωx ωy 0 w k k + s * ⟪k, k⟫_ℝ
    have hRead : L v = ⟪r⁻¹ • v, v⟫_ℝ :=
      (congrArg L hZ).symm.trans ((hA z z).symm.trans
        ((hT (r⁻¹ • v) z).trans (congrArg (fun k : State => ⟪r⁻¹ • v, k⟫_ℝ) hZ)))
    have hForm : physicalForm ωx ωy 0 w v v = (r⁻¹ - s) * ‖v‖ ^ 2 := by
      dsimp only [L] at hRead
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hRead
      linarith only [hRead]
    have hLower := hGap v hV ((real_inner_comm u v).symm.trans hOr)
    exact le_of_mul_le_mul_right (hLower.trans_eq hForm) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  exact ⟨Δ, hΔ, fun t x hx =>
    @compactResolventHeat_norm_le_of_complement_energy State _ _ _ R hCompact hPos.isSymmetric s t
      r₀ u hU (E₀ + Δ) hSpec x hx⟩

end C187.PassB
