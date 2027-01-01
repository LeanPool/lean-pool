/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.NativeThreshold

/-! # Landau's moving-receiver spectral sign criterion -/

@[expose] public section

namespace C19Landau

open C19Bogoliubov

noncomputable section

/-- The phase of one resolved native branch in the limiting clock and ruler. -/
def resolvedPhase (ξ x t : ℝ) : ℝ := ξ*x-resolvedFrequency ξ*t

/-- A receiver moving at speed `v` samples this signed phase rate. -/
def receiverFrequency (v ξ : ℝ) : ℝ := resolvedFrequency ξ-v*ξ

/-- The moving receiver's frequency shift is a coordinate readout of the
same phase, not an extra native field or force. -/
theorem moving_phase_readout (v ξ t : ℝ) :
    resolvedPhase ξ (v*t) t = -receiverFrequency v ξ*t := by
  unfold resolvedPhase receiverFrequency
  ring

theorem receiver_frequency_factor {ξ : ℝ} (hξ : 0 < ξ) (v : ℝ) :
    receiverFrequency v ξ = ξ*(resolvedSpeed ξ-v) := by
  unfold receiverFrequency resolvedSpeed
  have hne := hξ.ne'
  field_simp

/-- Below the derived threshold no positive resolved wave has a
nonpositive frequency in the moving receiver's readout. -/
theorem receiver_positive_below {v : ℝ} (hv : v ≤ criticalSpeed)
    {ξ : ℝ} (hξ : 0 < ξ) : 0 < receiverFrequency v ξ := by
  rw [receiver_frequency_factor hξ]
  apply mul_pos hξ
  linarith [resolved_speed_strict hξ]

/-- Above the derived threshold a positive resolved wave number exists
whose phase frequency changes sign for the moving receiver. -/
theorem receiver_negative_above {v : ℝ} (hv : criticalSpeed < v) :
    ∃ ξ : ℝ, 0 < ξ ∧ receiverFrequency v ξ < 0 := by
  have hex : ∃ ξ : ℝ, 0 < ξ ∧ resolvedSpeed ξ < v := by
    by_contra! h
    have hb : v ≤ criticalSpeed := (critical_speed_is_glb v).mp h
    linarith
  obtain ⟨ξ, hξ, hs⟩ := hex
  refine ⟨ξ, hξ, ?_⟩
  rw [receiver_frequency_factor hξ]
  exact mul_neg_of_pos_of_neg hξ (sub_neg.mpr hs)

end

end C19Landau
