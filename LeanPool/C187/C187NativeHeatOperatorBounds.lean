/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalHeatPairTypes

/-! Operator bounds read directly on the native oscillator graph. -/

@[expose] public section

open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "Bilin" => G →L[ℝ] G →L[ℝ] ℝ

theorem native_quarter_ambient_norm {B : Bilin}
    (hLower : ∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ B x x)
    (S : State →L[ℝ] G) (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) :
    ‖((J).comp S)‖ ≤ (4 : ℝ) := by
  have hJ (z : G) : ‖J z‖ ≤ ‖z‖ := by
    change ‖z.val.fst‖ ≤ ‖z‖
    exact WithLp.norm_fst_le _ z.val
  refine ((J).comp S).opNorm_le_bound (by norm_num) fun f => ?_
  change ‖J (S f)‖ ≤ 4 * ‖f‖
  by_cases hz : S f = 0
  · have hzero : J (S f) = 0 := (congrArg J hz).trans (map_zero J)
    rw [hzero, norm_zero]
    positivity
  have hPos := norm_pos_iff.mpr hz
  have hMass := (hLower (S f)).trans_eq (hS f (S f))
  have hBounds : (1 / 4 : ℝ) * ‖S f‖ * ‖S f‖ ≤ ‖f‖ * ‖S f‖ :=
    hMass.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hJ (S f))
        (norm_nonneg f)))
  have hCancel := le_of_mul_le_mul_right hBounds hPos
  exact (hJ (S f)).trans (by linarith only [hCancel])

theorem native_oscillator_ambient_positive {B : Bilin} (hB : IsCoercive B)
    (hSym : ∀ x y, B x y = B y x) (S : State →L[ℝ] G)
    (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) : ((J).comp S).IsPositive := by
  constructor
  · intro f k
    change ⟪J (S f), k⟫_ℝ = ⟪f, J (S k)⟫_ℝ
    calc
      _ = ⟪k, J (S f)⟫_ℝ := real_inner_comm _ _
      _ = B (S k) (S f) := (hS k (S f)).symm
      _ = B (S f) (S k) := hSym _ _
      _ = _ := hS f (S k)
  · intro f
    change 0 ≤ ⟪J (S f), f⟫_ℝ
    obtain ⟨c, hc, h⟩ := hB
    have hNonneg : 0 ≤ c * ‖S f‖ * ‖S f‖ :=
      mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)
    exact (hNonneg.trans (h (S f))).trans_eq ((hS f (S f)).trans (real_inner_comm _ _))

end C187.PassB
