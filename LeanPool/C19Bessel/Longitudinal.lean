/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.SmoothRing
public import LeanPool.C19Airy.Center

/-! # Longitudinal for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest MeasureTheory

/-- A one-sided axial band is the exact hypothesis needed for a positive
native axial group velocity. It is a property of the prepared spectrum. -/
def ForwardBand (dt lower : ℝ) (F : Spectrum) : Prop :=
  ∀ x : Torus, F x ≠ 0 → lower ≤ velocity dt 2 x

theorem positive_weight_of_nonzero (F : Spectrum) (x : Torus)
    (hx : F x ≠ 0) : 0 < weight F := by
  have hc : Continuous (fun y : Torus => Complex.normSq (F y)) :=
    Complex.continuous_normSq.comp F.continuous
  unfold weight
  apply integral_pos_of_integrable_nonneg_ne_zero (x := x)
    hc
    (continuous_integrable hc)
    (fun y => Complex.normSq_nonneg (F y))
  exact (Complex.normSq_pos.mpr hx).ne'

/-- The same native packet travels at least `lower` lattice lengths per native
time unit for every tick, provided its spectral power is in a one-sided band.
This is a direct application of the exact C19 Ehrenfest theorem, not a new
motion rule. -/
theorem forward_band_center_distance {dt lower : ℝ}
    (hs : StableStep dt) {F : Spectrum}
    (smooth : AxisSmooth 2 F) (hband : ForwardBand dt lower F)
    (x : Torus) (hx : F x ≠ 0) (n : ℕ) :
    (n : ℝ) * dt * lower ≤
      center 2 (packetAt dt F n) - center 2 (packetAt dt F 0) := by
  have hw : 0 < weight F := positive_weight_of_nonzero F x hx
  have hi : (∫ y : Torus, Complex.normSq (F y) * lower) ≤
      ∫ y : Torus, Complex.normSq (F y) * velocity dt 2 y := by
    have hc : Continuous (fun y : Torus => Complex.normSq (F y)) :=
      Complex.continuous_normSq.comp F.continuous
    apply integral_mono
    · exact continuous_integrable (hc.mul continuous_const)
    · exact continuous_integrable (hc.mul
        (continuous_velocity dt hs 2))
    · intro y
      by_cases hy : F y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (hband y hy)
          (Complex.normSq_nonneg (F y))
  have hm : lower ≤ mean F (velocity dt 2) := by
    unfold mean weight at *
    rw [integral_mul_const] at hi
    exact (le_div_iff₀ hw).2 (by simpa [mul_comm] using hi)
  rw [lattice_motion dt hs smooth n]
  have hdt : 0 < dt := hs.1
  have hn : 0 ≤ (n : ℝ) * dt :=
    mul_nonneg (Nat.cast_nonneg n) hdt.le
  have hmul := mul_le_mul_of_nonneg_left hm hn
  nlinarith only [hmul]

theorem forward_band_strict_travel {dt lower : ℝ}
    (hs : StableStep dt) (hlower : 0 < lower) {F : Spectrum}
    (smooth : AxisSmooth 2 F) (hband : ForwardBand dt lower F)
    (x : Torus) (hx : F x ≠ 0) (n : ℕ) (hn : 0 < n) :
    center 2 (packetAt dt F 0) < center 2 (packetAt dt F n) := by
  have hdist := forward_band_center_distance hs smooth hband x hx n
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdt : 0 < dt := hs.1
  nlinarith [mul_pos (mul_pos hn' hdt) hlower]

end C19Bessel
