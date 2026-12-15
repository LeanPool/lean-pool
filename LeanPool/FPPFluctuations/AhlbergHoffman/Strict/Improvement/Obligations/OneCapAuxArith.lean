/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxProb

/-!
# The arithmetic of the choice of constants in `oneCap`

Source: Part V, Section 8.4 ("Choose `ε < c ζ / 10`", `2 T C_K η ≤ ε`). With `κ = c ζ`, every error
term is at most
`κ N / 12` (four of them) or `κ N / 4` (the tail), so that
`mBar c N ≤ 2 (K + a + b) ≤ 5 κ N / 6 < c ζ N`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.OneCapAux

/-- The terms `ε_n N` and `T |𝓘|` of the cap sum are at most `κ N / 12`. -/
theorem bound_K {ep CK η T Nn κ : ℝ} (hT : 0 ≤ T) (hep : ep ≤ κ / (24 * (T + 1)))
    (hηT : T * CK * η ≤ κ / 24) (hNn : 0 ≤ Nn) :
    ep * Nn + T * ((CK * η + ep) * Nn) ≤ κ * Nn / 12 := by
  have h1 : ep * (T + 1) ≤ κ / 24 := by
    have h0 : (0 : ℝ) < T + 1 := by linarith only [hT]
    calc ep * (T + 1) ≤ κ / (24 * (T + 1)) * (T + 1) := mul_le_mul_of_nonneg_right hep h0.le
      _ = κ / 24 := by field_simp
  have h2 : ep * Nn + T * ((CK * η + ep) * Nn) = (ep * (T + 1) + T * CK * η) * Nn := by ring
  rw [h2]
  have h3 : ep * (T + 1) + T * CK * η ≤ κ / 12 := by linarith only [h1, hηT]
  calc (ep * (T + 1) + T * CK * η) * Nn ≤ (κ / 12) * Nn := mul_le_mul_of_nonneg_right h3 hNn
    _ = κ * Nn / 12 := by ring

/-- The tail bound `C N / F' + C_F + C_F (N + 1) / √T` is at most `κ N / 4`. -/
theorem bound_tail {C CF F' T Nn κ : ℝ} (hCF : 0 < CF) (hF' : 0 < F') (hκ : 0 < κ) (hNn1 : 1 ≤ Nn)
    (hF : 12 * C / κ ≤ F') (hNnC : 12 * CF / κ ≤ Nn) (hT : 24 * CF / κ ≤ Real.sqrt T) :
    C * Nn / F' + CF + CF * (Nn + 1) / Real.sqrt T ≤ κ * Nn / 4 := by
  have hs : 0 < Real.sqrt T := lt_of_lt_of_le (by positivity) hT
  have h1 : C * Nn / F' ≤ κ * Nn / 12 := by
    rw [div_le_iff₀ hF']
    have : 12 * C ≤ κ * F' := by
      rw [div_le_iff₀ hκ] at hF; linarith only [hF]
    nlinarith only [this, hNn1]
  have h2 : CF ≤ κ * Nn / 12 := by
    rw [div_le_iff₀ hκ] at hNnC; linarith only [hNnC]
  have h3 : CF * (Nn + 1) / Real.sqrt T ≤ κ * Nn / 12 := by
    rw [div_le_iff₀ hs]
    have h4 : 24 * CF ≤ κ * Real.sqrt T := by
      rw [div_le_iff₀ hκ] at hT; linarith only [hT]
    nlinarith only [h4, hNn1, hCF, hκ]
  linarith only [h1, h2, h3]

/-- The conclusion `mBar ≤ ζ` from `mBar c N ≤ 2 (K + a + b)`. -/
theorem bound_final {mbar c ζ Nn K a b : ℝ} (hc : 0 < c) (hζ : 0 < ζ) (hNn : 0 < Nn)
    (hK : K ≤ c * ζ * Nn / 12) (ha : a ≤ c * ζ * Nn / 4) (hb : b ≤ c * ζ * Nn / 12)
    (hM : mbar * (c * Nn) ≤ 2 * (K + a + b)) : mbar ≤ ζ := by
  have hpos : 0 < c * ζ * Nn := by positivity
  have h1 : mbar * (c * Nn) ≤ ζ * (c * Nn) := by linarith only [hM, hK, ha, hb, hpos]
  exact le_of_mul_le_mul_right h1 (mul_pos hc hNn)

end AhlbergHoffman.Strict.Improvement.OneCapAux
