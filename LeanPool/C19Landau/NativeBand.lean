/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.ResolvedBand

/-! # Native occupied witnesses across a fixed receiver's spectral band

The receiver and resolved pitch are fixed before native refinement. Each
statement retains the actual two-field live-mode witness on the appropriate
prepared occupied history. It does not turn the prepared family into a single
fixed medium. -/

@[expose] public section
namespace C19Landau

open C19Bogoliubov C19Jeans Filter Set
open scoped Topology
noncomputable section


/-- The native receiver's phase rate converges to the resolved rate for each
fixed positive pitch. The two rates use the same receiver speed. -/
theorem native_receiver_converges {ξ : ℝ} (hξ : 0 < ξ) (v : ℝ) :
    Tendsto (fun n => nativeReceiverFrequency v ξ n) atTop
      (𝓝 (receiverFrequency v ξ)) := by
  have h := slow_frequency_converges hξ
  convert h.sub_const (v*ξ) using 1
  · funext n
    rfl
  · rw [resolved_frequency_formula ξ]
    rfl

/-- Every pitch strictly below the action-derived crossing eventually has
a negative exact native moving phase rate and a live two-field mode. -/
theorem native_negative_below_crossing {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ)
    (hband : ξ < receiverCrossing v) :
    ∀ᶠ n in atTop,
      nativeReceiverFrequency v ξ n < 0 ∧
      ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
        (axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  have hlimit := receiver_negative_below_crossing hv hξ hband
  have hsign := (native_receiver_converges hξ v).eventually
    (gt_mem_nhds hlimit)
  filter_upwards [hsign, (bogoliubov_live_limit ξ hξ).2.1] with n hn hw
  exact ⟨hn, hw⟩

/-- Every pitch strictly above the crossing eventually has a positive exact
native moving phase rate and a live two-field mode. -/
theorem native_positive_above_crossing {v ξ : ℝ}
    (hv : criticalSpeed < v) (hband : receiverCrossing v < ξ) :
    ∀ᶠ n in atTop,
      0 < nativeReceiverFrequency v ξ n ∧
      ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
        (axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  have hξ : 0 < ξ := lt_trans (receiver_crossing_positive hv) hband
  have hlimit := receiver_positive_above_crossing hv hband
  have hsign := (native_receiver_converges hξ v).eventually
    (lt_mem_nhds hlimit)
  filter_upwards [hsign, (bogoliubov_live_limit ξ hξ).2.1] with n hn hw
  exact ⟨hn, hw⟩

/-- At the resolved crossing the exact native rates tend to zero; this does
not assert that any finite lattice has an exactly zero mode. -/
theorem native_at_crossing_tendsto_zero {v : ℝ}
    (hv : criticalSpeed < v) :
    Tendsto (fun n => nativeReceiverFrequency v (receiverCrossing v) n)
      atTop (𝓝 0) := by
  convert native_receiver_converges (receiver_crossing_positive hv) v using 1
  exact congrArg nhds (receiver_zero_at_crossing hv).symm

/-- For a fixed pitch below the crossing, the negative receiver signal has
an eventual strict margin equal to any smaller positive fraction of its
resolved gap. This makes the sign robust to bounded readout errors. -/
theorem native_negative_margin {v ξ δ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ)
    (hband : ξ < receiverCrossing v)
    (_hδ : 0 < δ) (hmargin : δ < -receiverFrequency v ξ) :
    ∀ᶠ n in atTop, nativeReceiverFrequency v ξ n < -δ := by
  have hlimit := receiver_negative_below_crossing hv hξ hband
  have hs : receiverFrequency v ξ < -δ := by linarith
  exact (native_receiver_converges hξ v).eventually (gt_mem_nhds hs)

/-- The corresponding positive margin above the crossing is likewise
eventually protected from smaller readout errors. -/
theorem native_positive_margin {v ξ δ : ℝ}
    (hv : criticalSpeed < v) (hband : receiverCrossing v < ξ)
    (_hδ : 0 < δ) (hmargin : δ < receiverFrequency v ξ) :
    ∀ᶠ n in atTop, δ < nativeReceiverFrequency v ξ n := by
  have hξ : 0 < ξ := lt_trans (receiver_crossing_positive hv) hband
  exact (native_receiver_converges hξ v).eventually (lt_mem_nhds hmargin)

/-- Every fixed positive pitch has an exact native live-mode witness on
sufficiently refined grids, independently of where it lies relative to a
particular moving receiver. -/
theorem native_band_live {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∃ u,
      LiveSound (LeanDirac.periodicC19Geometry (n+3))
        (axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u :=
  (bogoliubov_live_limit ξ hξ).2.1

/-- Finite selections on both sides of one crossing can be witnessed on the
same sufficiently refined grid index. Their occupied preparations may still
be different, as the common-background obstruction records. -/
theorem native_two_pitches_opposite_signs {v xiLo xiHi : ℝ}
    (hv : criticalSpeed < v) (hlo : 0 < xiLo)
    (hloband : xiLo < receiverCrossing v)
    (hhiband : receiverCrossing v < xiHi) :
    ∀ᶠ n in atTop,
      (nativeReceiverFrequency v xiLo n < 0 ∧
        ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
          (axisRipple (n+3) 1) 0
          (waveDensity xiLo n) (periodicSymbol n) (waveSlope xiLo n) u) ∧
      (0 < nativeReceiverFrequency v xiHi n ∧
        ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
          (axisRipple (n+3) 1) 0
          (waveDensity xiHi n) (periodicSymbol n) (waveSlope xiHi n) u) := by
  filter_upwards [native_negative_below_crossing hv hlo hloband,
    native_positive_above_crossing hv hhiband] with n hn hp
  exact ⟨hn, hp⟩

/-- The exact native moving-rate comparison is monotone in receiver speed
at any fixed positive pitch and grid. This uses only the receiver readout,
and does not assume another evolution law for the wave. -/
theorem native_receiver_strictAnti_speed {ξ : ℝ} (hξ : 0 < ξ)
    (n : ℕ) : StrictAnti (fun v => nativeReceiverFrequency v ξ n) := by
  intro v₁ v₂ hv
  unfold nativeReceiverFrequency
  nlinarith

/-- Once a fixed native mode is negative for a receiver, every faster
receiver measures the same mode with a strictly more negative phase rate. -/
theorem native_negative_persists_faster {ξ v₁ v₂ : ℝ} (hξ : 0 < ξ)
    (hv : v₁ < v₂) (n : ℕ)
    (hneg : nativeReceiverFrequency v₁ ξ n < 0) :
    nativeReceiverFrequency v₂ ξ n < 0 := by
  exact lt_trans (native_receiver_strictAnti_speed hξ n hv) hneg

/-- At a fixed grid and pitch, a positive moving rate persists for every
slower receiver. This is a kinematic comparison, not an emission law. -/
theorem native_positive_persists_slower {ξ v₁ v₂ : ℝ} (hξ : 0 < ξ)
    (hv : v₁ < v₂) (n : ℕ)
    (hpos : 0 < nativeReceiverFrequency v₂ ξ n) :
    0 < nativeReceiverFrequency v₁ ξ n := by
  exact lt_trans hpos (native_receiver_strictAnti_speed hξ n hv)

end
end C19Landau
