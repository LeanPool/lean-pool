/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.MovingReceiver

/-! # Native witnesses on both sides of the spectral threshold -/

@[expose] public section

namespace C19Landau

open C19Bogoliubov C19Jeans Filter Set
open scoped Topology

noncomputable section

/-- Native moving-receiver phase rate, using the exact centered phase readout. -/
def nativeReceiverFrequency (v ξ : ℝ) (n : ℕ) : ℝ := slowFrequency ξ n-v*ξ

theorem native_receiver_factor {ξ : ℝ} (hξ : 0 < ξ) (v : ℝ) (n : ℕ) :
    nativeReceiverFrequency v ξ n = ξ*(nativeSpeed ξ n-v) := by
  unfold nativeReceiverFrequency nativeSpeed
  have hne := hξ.ne'
  field_simp

/-- At or below the derived threshold, each fixed positive resolved wave
number eventually has an exact occupied native witness with positive
moving-receiver phase rate. -/
theorem native_receiver_positive_below {v : ℝ} (hv : v ≤ criticalSpeed)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop,
      0 < nativeReceiverFrequency v ξ n ∧
      ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
        (C19Jeans.axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  filter_upwards [native_live_above_critical hξ] with n hn
  obtain ⟨hs, u, hw⟩ := hn
  refine ⟨?_, ⟨u, hw⟩⟩
  rw [native_receiver_factor hξ]
  exact mul_pos hξ (sub_pos.mpr (lt_of_le_of_lt hv hs))

/-- Above the threshold one fixed positive wave number has exact native
occupied witnesses whose moving-receiver phase rate is eventually negative. -/
theorem native_receiver_negative_above {v : ℝ} (hv : criticalSpeed < v) :
    ∃ ξ : ℝ, 0 < ξ ∧
      ∀ᶠ n : ℕ in atTop,
        nativeReceiverFrequency v ξ n < 0 ∧
        ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
          (C19Jeans.axisRipple (n+3) 1) 0
          (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  obtain ⟨ξ, hξ, hs⟩ := receiver_negative_above hv
  have hr : resolvedSpeed ξ < v := by
    rw [receiver_frequency_factor hξ] at hs
    by_contra h
    have hp := mul_nonneg hξ.le (sub_nonneg.mpr (le_of_not_gt h))
    linarith
  refine ⟨ξ, hξ, ?_⟩
  have hupper := (native_speed_converges hξ).eventually (gt_mem_nhds hr)
  filter_upwards [hupper, (bogoliubov_live_limit ξ hξ).2.1] with n hn hw
  refine ⟨?_, hw⟩
  rw [native_receiver_factor hξ]
  exact mul_neg_of_pos_of_neg hξ (sub_neg.mpr hn)

end

end C19Landau
