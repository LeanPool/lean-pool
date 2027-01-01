/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Periodic

/-! # Exact revival of the four-tick orthogonalizing packet -/

@[expose] public section

open Complex C19SpeedLimit C19Core.CoarseGraining

namespace C19Recurrence

/-- The exact stable step that orthogonalizes the specified band-edge pair at
four ticks returns the entire packet at eight, up to a unit common phase. -/
theorem edge_revival_at_eight_aux {h : ℝ} (hs : StableBand h)
    (gap : 4 * (tickAngle h 425 - tickAngle h 361) = Real.pi) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j x, packet 4 h edgePacket 8 j x =
      z * packet 4 h edgePacket 0 j x := by
  have hk0 : h ^ 2 * (361 : ℝ) ≤ 4 := by nlinarith [sq_nonneg h, hs.2]
  have hk1 : h ^ 2 * (425 : ℝ) ≤ 4 := hs.2.le
  let z := harmonicPhaseStep h 361 ^ 8
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [core_root_eq_exp hs.1.le (by norm_num : (0 : ℝ) ≤ 361) hk0]
    simp [norm_pow]
  have phases : harmonicPhaseStep h 425 ^ 8 = z := by
    dsimp [z]
    rw [core_root_eq_exp hs.1.le (by norm_num : (0 : ℝ) ≤ 425) hk1,
        core_root_eq_exp hs.1.le (by norm_num : (0 : ℝ) ≤ 361) hk0,
        ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    push_cast
    have gap8 : (8 : ℝ) * tickAngle h 425 = 8 * tickAngle h 361 + 2 * Real.pi := by linarith
    have he : (8 : ℂ) * ((tickAngle h 425 : ℂ) * I) =
        8 * ((tickAngle h 361 : ℂ) * I) + (2 * (Real.pi : ℂ)) * I := by
      have hcast : (8 : ℂ) * (tickAngle h 425 : ℂ) =
          8 * (tickAngle h 361 : ℂ) + 2 * (Real.pi : ℂ) := by exact_mod_cast gap8
      linear_combination I * hcast
    rw [he, Complex.exp_add]
    have hone : Complex.exp ((2 * (Real.pi : ℂ)) * I) = 1 := by
      rw [show (2 * (Real.pi : ℂ)) * I = (Real.pi : ℂ) * I + (Real.pi : ℂ) * I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      norm_num
    rw [hone, mul_one]
  have returning (k : PacketMode 4) :
      modeAt h (packetRates 4) edgePacket 8 k =
        z * modeAt h (packetRates 4) edgePacket 0 k := by
    by_cases hl : k = lowMode
    · subst k
      simp [modeAt, lowMode_rate, z]
    by_cases hh : k = highMode
    · subst k
      simp [modeAt, highMode_rate, phases]
    · simp [modeAt, edgePacket, hl, hh]
  refine ⟨z, hz, ?_⟩
  intro j x
  unfold packet synthesis
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [returning]; ring

/-- One and the same unforced periodic packet is orthogonal at tick four and
revives exactly at tick eight. -/
theorem orthogonal_four_revives_eight :
    ∃ h, StableBand h ∧
      nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket 4) = 0 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j x, packet 4 h edgePacket 8 j x =
        z * packet 4 h edgePacket 0 j x := by
  obtain ⟨h, hs, gap⟩ := exists_band_tick_four_step
  obtain ⟨hz, _, _⟩ := twoMode_tick_saturation (n := 4) hs.1
    (by norm_num : (0 : ℝ) ≤ 361) (by norm_num : (361 : ℝ) ≤ 425) hs.2.le gap
  exact ⟨h, hs, (edgePacket_overlap h 4).trans hz, edge_revival_at_eight_aux hs gap⟩

end C19Recurrence
