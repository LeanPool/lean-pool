/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.Roots
public import LeanPool.C19JeansInstability.Witness

/-! # The two acoustic roots are visible in native matter density -/

@[expose] public section
namespace C19Bogoliubov

open Complex LeanDirac C19Jeans C19Core.CoarseGraining Set
noncomputable section

theorem bands_positive {s : ℝ} (hs : s ∈ slowBand ∨ s ∈ fastBand) : 0 < s ∧ s < 3 := by
  rcases hs with h | h <;>
    change _ < s ∧ s < _ at h <;>
    constructor <;> linarith [h.1,h.2]

theorem regulator_gap_nonzero {s : ℝ} (hs : s ∈ slowBand ∨ s ∈ fastBand) :
    regulatorGap seed s ≠ 0 := by
  have hz := seed_stiffness_bounds
  rcases hs with h | h
  · change (64/1000 : ℝ) < s ∧ s < 65/1000 at h
    unfold regulatorGap
    exact (show 0 < regulatorStiffness seed-s by linarith [h.2,hz.1]).ne'
  · change (2486/1000 : ℝ) < s ∧ s < 2487/1000 at h
    unfold regulatorGap
    exact (show regulatorStiffness seed-s < 0 by linarith [h.1,hz.2]).ne

theorem small_temporal_band {k s : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand) : -(1 / 2 : ℝ) < -k * s ∧ -k * s < 0 := by
  obtain ⟨hs₀, hs₁⟩ := bands_positive hs
  have hl := mul_lt_mul_of_pos_right hk.2 hs₀
  refine ⟨by linarith, by nlinarith [mul_pos hk.1 hs₀]⟩

theorem radial_diagonal_positive {k s : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand) : 0 < radialDiagonal seed k (-k * s) := by
  rw [radial_diagonal_restore]
  have h := (small_temporal_band hk hs).1
  have hz : 0 < regulatorStiffness seed := by linarith [seed_stiffness_bounds.1]
  unfold regulatorGap
  nlinarith [seed_chi_radial_bound, mul_pos hk.1 hz]

theorem mode_nonsingular {k s : ℝ}
    (hk : k ∈ Ioo (0 : ℝ) (1 / 8)) (hs : s ∈ slowBand ∨ s ∈ fastBand)
    (he : acoustic seed k s = 0) :
    radialDiagonal seed k (-k * s) ≠ 0 ∧ phaseDiagonal seed k (-k * s) ≠ 0 ∧
      phaseMinor seed k (-k * s) ≠ 0 := by
  have hr := (radial_diagonal_positive hk hs).ne'
  have hp : phaseDiagonal seed k (-k * s) ≠ 0 := by
    rw [phase_diagonal_restore]
    exact mul_ne_zero hk.1.ne' (regulator_gap_nonzero hs)
  have ht : 0 < 4/timeStep^2+(-k * s) := by
    have ht := (small_temporal_band hk hs).1
    norm_num [timeStep]
    linarith
  have hd : determinant seed k (-k * s) = 0 := by rw [acoustic_native, he, mul_zero]
  refine ⟨hr,hp,?_⟩
  intro h
  unfold determinant at hd
  rw [h,mul_zero,zero_add] at hd
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    seed_carrier_sine_positive.ne' (small_temporal_band hk hs).2.ne) ht.ne') hr) hp) hd

/-- The positive rotating-frequency multiplier of the acoustic root. -/
def tone (k s : ℝ) : ℂ := unitMultiplier (-k * s)

theorem tone_real (k s : ℝ) : (tone k s).re = 1-timeStep^2*k*s/2 := by
  change 1-timeStep^2*(-(-k * s))/2 = _
  ring

theorem tone_laws {k s : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand) :
    MultiplierLaw (-k * s) (tone k s) ∧ normSq (tone k s) = 1 ∧ (tone k s).re < 1 :=
  unit_multiplier_law (small_temporal_band hk hs).1 (small_temporal_band hk hs).2

theorem tones_separate {k s t : ℝ} (hk : 0 < k) (hst : s < t) :
    (tone k t).re < (tone k s).re := by
  rw [tone_real, tone_real]
  have ht : 0 < timeStep^2*k := by unfold timeStep; positivity
  linarith [mul_lt_mul_of_pos_left hst ht]

/-- Both exact dynamics and the observed density derivative hold for a prepared mode. -/
structure LiveSound {Site : Type} [Fintype Site] (g : C19Lattice Site)
    (φ : Site → ℝ) (origin : Site) (b k s : ℝ) (u : ℕ → Components ℝ) : Prop where
  /-- Free evolution of both fields for every real launch strength and every elapsed step. -/
  native : ∀ x n,
    let a := nativeModeHistory g b φ u x
    let q := fun j => carrierLayer (carrier b ^ j) (layer (a j).1 (a j).2)
    LeanGauge.advance timeStep (c19Bond g) (q n) (q (n+1)) = q (n+2)
  /-- Exact-history derivative of the native site matter population. -/
  density : ∀ n i,
    HasDerivAt (fun x => normSq (carrier b^n*(nativeModeHistory g b φ u x n).1 i))
      (2*matterAmplitude b*((tone k s)^n).re*φ i) 0
  /-- The regulator amplitude derivative is nonzero at the normalized launch site. -/
  regulator : ∃ v : ℂ, v.re ≠ 0 ∧
    HasDerivAt (fun x => (nativeModeHistory g b φ u x 0).2 origin) v 0
  /-- The first density amplitude is positive at the reference site. -/
  visible : 0 < 2*matterAmplitude b*φ origin
  /-- The bounded temporal multiplier is nonstationary. -/
  multiplier : normSq (tone k s) = 1 ∧ (tone k s).re < 1

/-- Turn a nonsingular interior temporal root into live field histories on any admissible orbit. -/
theorem native_sound_of_root {Site : Type} [Fintype Site] {g : C19Lattice Site}
    {φ : Site → ℝ} {origin : Site} {b k s : ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) (ho : φ origin = 1)
    (hk : 0 < k) (hmin : -(1 / 2 : ℝ) < -k * s) (hmax : -k * s < 0)
    (hdet : determinant b k (-k * s) = 0)
    (hr : radialDiagonal b k (-k * s) ≠ 0) (hp : phaseDiagonal b k (-k * s) ≠ 0)
    (hh : phaseMinor b k (-k * s) ≠ 0) :
    ∃ u, LiveSound g φ origin b k s u := by
  obtain ⟨hz,hn,hre⟩ := unit_multiplier_law hmin hmax
  let a := eigenComponents b k (-k * s) (temporalOdd (-k * s) (tone k s))
  let u := realHistory (tone k s) a
  have ha := modal_rows_of_det hb hz hdet hr hp hh
  have hu (n : ℕ) : RippleRows b k u n := ripple_rows_of_modes hz ha n
  have hp₀ : 0 < matterAmplitude b := Real.sqrt_pos.mpr (occupation_pos hb.belowVacuum)
  have hc₀ : 0 < chiAmplitude b := Real.sqrt_pos.mpr hb.positive
  refine ⟨u, perturbed_history_exact g hb φ u, ?_, ?_,
    by rw [ho]; positivity, hn, hre⟩
  · intro n i
    have hdens : (u n).matterRadial = ((tone k s)^n).re := by
      simp [u,a,realHistory,eigenComponents]
    simpa only [hdens] using exact_density_response hb hm u hu n i
  · have hmix : 0 < realMix b k := by unfold realMix gamma; positivity
    have hq : -(realMix b k)/(radialDiagonal b k (-k * s)) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hmix.ne') hr
    have hchi : (u 0).chiRadial ≠ 0 := by
      simpa [u, a, realHistory, eigenComponents, ← ofReal_div, ← ofReal_neg] using hq
    refine ⟨complexChi (u 0), hchi, ?_⟩
    simp only [nativeModeHistory]
    have h := (initial_mode_derivative b φ (u 0) origin).2
    simpa only [ho, ofReal_one, mul_one] using h

/-- Both branches of the fixed occupied test use the same exact density readout. -/
theorem exact_sound {Site : Type} [Fintype Site] {g : C19Lattice Site}
    {φ : Site → ℝ} {origin : Site} {k s : ℝ}
    (hm : SpatialMode g k φ) (ho : φ origin = 1)
    (hk : k ∈ Ioo (0 : ℝ) (1 / 8)) (hs : s ∈ slowBand ∨ s ∈ fastBand)
    (he : acoustic seed k s = 0) : ∃ u, LiveSound g φ origin seed k s u := by
  obtain ⟨hr,hp,hh⟩ := mode_nonsingular hk hs he
  obtain ⟨hmin,hmax⟩ := small_temporal_band hk hs
  have hd : determinant seed k (-k * s) = 0 := by rw [acoustic_native,he,mul_zero]
  exact native_sound_of_root seed_background hm ho hk.1 hmin hmax hd hr hp hh

end
end C19Bogoliubov
