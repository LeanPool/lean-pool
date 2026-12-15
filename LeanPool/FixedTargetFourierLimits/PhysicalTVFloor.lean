/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.NoisyShiftCover
public import LeanPool.FixedTargetFourierLimits.PhysicalTimeK
public import LeanPool.FixedTargetFourierLimits.FourierTV
public import LeanPool.FixedTargetFourierLimits.NoisyTargetPMF
public import Mathlib.Tactic

/-! PhysicalTVFloor for the selected C153 scope. -/

@[expose] public section

noncomputable section

open C153.FiniteSampleCH
open C153.FourierTV

namespace C153.PhysicalTVFloor

/-- For the exact noisy-shift target, every fixed positive hidden dimension and
finite spatial range has a strictly positive first-q total-variation error
floor against the actual physical integer-time one-time displacement laws. -/
theorem noisy_shift_positive_tv_floor {q R : ℕ} (hq : 0 < q)
    (D : ℝ) (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ε < tvDistance
          (C153.NoisyTargetPMF.noisyShiftLaw D (le_of_lt hD) k)
          (C153.PhysicalTimeK.physicalTimeLaw m k) := by
  obtain ⟨δ, hδ, hfloor⟩ :=
    C153.NoisyShiftCover.noisy_shift_positive_fourier_floor hq D hD
  refine ⟨δ / 2, by positivity, ?_⟩
  intro m
  obtain ⟨k, hk, hk0, z, hz, hgap⟩ := hfloor m
  refine ⟨k, hk, hk0, ?_⟩
  have htv := C153.FourierTV.fourier_diff_le_two_tv
    (C153.NoisyTargetPMF.noisyShiftLaw D (le_of_lt hD) k)
    (C153.PhysicalTimeK.physicalTimeLaw m k) z hz
  rw [C153.NoisyTargetPMF.noisyShiftLaw_fourier D (le_of_lt hD) k z hz,
    C153.PhysicalTimeK.physicalTimeLaw_fourier m k z hz] at htv
  linarith


end C153.PhysicalTVFloor
