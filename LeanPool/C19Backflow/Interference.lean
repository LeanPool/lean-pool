/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBackflowDerivation at commit
295f968139b947175e52c32c5e420bd67a734324.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Backflow.Persistence

/-! # Interference and the amplitude window -/

@[expose] public section

namespace Backflow

open Complex

noncomputable section

/-- A change of the fast-mode weight with the two lattice momenta fixed. -/
def preparedLine (weight : ℝ) (x : Axis) : ℂ :=
  character (-1) x - (weight : ℂ) * character (-2) x

theorem winning_line (h : ℝ) (x : Axis) : preparedLine (4 / 5) x = line h 0 x := by
  rw [initial_line, preparedLine]
  push_cast
  ring

/-- The two-mode interference term can reverse the selected plane current. -/
theorem general_right_cut (weight : ℝ) :
    rightFlux (preparedLine weight 0) (preparedLine weight 1) =
      -12 * (1 - weight) * (weight - diagonalPart) := by
  unfold preparedLine rightFlux LeanGauge.Matter.cross
  have hz (k : Axis) : character k 0 = 1 := by simp [character]
  rw [hz, hz, slow_character_one, fast_character_one]
  simp [Complex.mul_im, Complex.mul_re]
  ring

/-- The reverse sign is exact on an open amplitude interval. -/
theorem backflow_weight_iff (weight : ℝ) :
    rightFlux (preparedLine weight 0) (preparedLine weight 1) < 0 ↔
      diagonalPart < weight ∧ weight < 1 := by
  rw [general_right_cut]
  have hd : diagonalPart < 1 := by linarith [diagonalPart_upper]
  constructor
  · intro h
    have hp : 0 < (1 - weight) * (weight - diagonalPart) := by nlinarith only [h]
    rcases (mul_pos_iff.mp hp) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      linarith
  · rintro ⟨hw, hw'⟩
    have hp := mul_pos (sub_pos.mpr hw') (sub_pos.mpr hw)
    nlinarith only [hp]

/-- Multiplying both endpoints by the same unit temporal phase preserves current. -/
theorem right_flux_common_phase (z u v : ℂ) (hz : ‖z‖ = 1) :
    rightFlux (u * z) (v * z) = rightFlux u v := by
  have hunit : (starRingEnd ℂ) z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  unfold rightFlux LeanGauge.Matter.cross
  rw [star_mul]
  change -12 * (((starRingEnd ℂ) z * (starRingEnd ℂ) u) * (v * z)).im =
    -12 * ((starRingEnd ℂ) u * v).im
  rw [show ((starRingEnd ℂ) z * (starRingEnd ℂ) u) * (v * z) =
      ((starRingEnd ℂ) u * v) * ((starRingEnd ℂ) z * z) by ring, hunit, mul_one]

/-- Each pure mode retains its forward-current sign at every committed tick. -/
theorem forward_modes_at_tick {h : ℝ} (hs : C19SpeedLimit.StableBand h)
    (k x : Axis) (hk : k = -1 ∨ k = -2) (n : ℕ) :
    0 < rightFlux (character k x * C19Wigner.root 8 h (axial k) ^ n)
      (character k (x + 1) * C19Wigner.root 8 h (axial k) ^ n) := by
  rw [right_flux_common_phase]
  · exact forward_modes k hk x
  · rw [norm_pow, root_band_norm hs, one_pow]

/-- Both readouts are strict on the same nonempty interval. -/
theorem specimen_strict_backflow :
    planeTransfer specimenStep 16 0 < 0 ∧
    slabCharge specimenStep 0 < slabCharge specimenStep 16 := by
  obtain ⟨hr, hs⟩ := compact_interval_backflow (ticks := 16) le_rfl
  unfold specimenStep
  norm_num [specimenStep] at hr hs
  constructor <;> linarith

end

end Backflow
