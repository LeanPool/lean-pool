/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.FixedBackground

/-! # The unscaled spectrum on one critical occupied medium -/

@[expose] public section
namespace C19Landau

open C19Bogoliubov C19Jeans LeanDirac C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

private theorem critical_radial_rest_zero : radialRest (criticalDensity 0) = 0 := by
  rw [radial_rest_identity, critical_well_slope]
  ring

/-- At zero temporal rate, every positive spatial symbol has a positive
exact determinant on the one fixed critical occupied background. -/
theorem critical_acoustic_at_rate_zero_pos {k : ℝ} (hk : 0 < k) :
    0 < acoustic (criticalDensity 0) k 0 := by
  have hp := critical_phase_positive
  have hr := critical_radial_linear_positive
  have he : acoustic (criticalDensity 0) k 0 =
      (k*radialLinear (criticalDensity 0) 0 +
        k^2*phaseBlock (criticalDensity 0) 0)*phaseBlock (criticalDensity 0) 0 := by
    unfold acoustic
    rw [critical_radial_rest_zero]
    ring
  rw [he]
  exact mul_pos (add_pos (mul_pos hk hr) (mul_pos (sq_pos_of_pos hk) hp)) hp

/-- At zero spatial symbol, a positive slow rate below the regulator
stiffness has the opposite sign. -/
theorem critical_acoustic_at_space_zero_neg {s : ℝ}
    (hs : 0 < s) (hsmall : s < regulatorStiffness (criticalDensity 0)) :
    acoustic (criticalDensity 0) 0 s < 0 := by
  have hr := critical_chi_radial_positive
  have ht : 0 < timeFactor := by norm_num [timeFactor, timeStep]
  have hc := critical_carrier_sine_positive
  have hg : 0 < regulatorGap (criticalDensity 0) s := by
    unfold regulatorGap
    linarith
  have he : acoustic (criticalDensity 0) 0 s =
      -(carrierSinSq (criticalDensity 0)*s*timeFactor*
        chiRadial (criticalDensity 0)*regulatorGap (criticalDensity 0) s) := by
    unfold acoustic
    rw [critical_radial_rest_zero]
    ring
  rw [he]
  exact neg_lt_zero.mpr (by positivity)

/-- For every requested positive slow rate, sufficiently large periodic
boxes have a positive exact determinant root below it, all on the *same*
occupied χ background. No wave-number-dependent density is prepared. -/
theorem critical_arbitrarily_slow_roots {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ s : ℝ,
      0 < s ∧ s < ε ∧ acoustic (criticalDensity 0) (periodicSymbol n) s = 0 := by
  let d := min (ε/2) (regulatorStiffness (criticalDensity 0)/2)
  have hd : 0 < d := lt_min (by linarith) (by
    linarith [critical_regulator_stiffness_positive])
  have hde : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdr : d < regulatorStiffness (criticalDensity 0) :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [critical_regulator_stiffness_positive])
  have hneg := critical_acoustic_at_space_zero_neg hd hdr
  have ht : Tendsto (fun k => acoustic (criticalDensity 0) k d) (𝓝 0)
      (𝓝 (acoustic (criticalDensity 0) 0 d)) :=
    (acoustic_continuous_space (criticalDensity 0) d).continuousAt
  have he := periodic_symbol_tendsto_zero.eventually
    (ht.eventually (gt_mem_nhds hneg))
  filter_upwards [he] with n hn
  have hk := periodic_symbol_positive n
  obtain ⟨s, hs, hz⟩ := open_root_of_signs
    ((acoustic_continuous_rate (criticalDensity 0) (periodicSymbol n)).neg)
    hd (neg_lt_zero.mpr (critical_acoustic_at_rate_zero_pos hk))
    (neg_pos.mpr hn)
  exact ⟨s, hs.1, lt_trans hs.2 hde, neg_eq_zero.mp hz⟩

/-- The exact action-derived determinant roots above correspond to live
two-field density modes on one fixed occupied history, rather than merely
formal roots of a reduced polynomial. -/
theorem critical_live_modes_arbitrarily_slow_rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ s u,
      0 < s ∧ s < ε ∧
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (criticalDensity 0) (periodicSymbol n) s u := by
  have hcont : Continuous (fun s : ℝ => phaseBlock (criticalDensity 0) s) := by
    unfold phaseBlock matterGap regulatorGap matterStiffness regulatorStiffness
      carrierCos mixingSquared
    fun_prop
  obtain ⟨δ, hδ, hphase⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.tendsto.eventually (lt_mem_nhds critical_phase_positive))
  let e := min (min (ε/2) (δ/2))
    (min (regulatorStiffness (criticalDensity 0)/2) (1/4))
  have he : 0 < e := by
    dsimp [e]
    exact lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith [critical_regulator_stiffness_positive]) (by norm_num))
  have heε : e < ε := lt_of_le_of_lt (le_trans (min_le_left _ _)
    (le_trans (min_le_left _ _) (le_refl _))) (by linarith)
  have heδ : e < δ := lt_of_le_of_lt
    (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have her : e < regulatorStiffness (criticalDensity 0) := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (by linarith [critical_regulator_stiffness_positive])
  have heq : e ≤ (1/4 : ℝ) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsmall := critical_arbitrarily_slow_roots he
  have hsym := periodic_symbol_tendsto_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hsmall,hsym] with n hn hkn
  obtain ⟨s,hs,hsε,hroot⟩ := hn
  have hk := periodic_symbol_positive n
  have hsg : 0 < regulatorGap (criticalDensity 0) s := by
    unfold regulatorGap
    linarith
  have hp : 0 < phaseBlock (criticalDensity 0) s := by
    apply hphase
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    linarith
  have hks : periodicSymbol n*s < 1/2 := by nlinarith
  have hmin : -(1/2 : ℝ) < -periodicSymbol n*s := by linarith
  have hmax : -periodicSymbol n*s < 0 := by nlinarith
  have hdet : determinant (criticalDensity 0) (periodicSymbol n)
      (-periodicSymbol n*s) = 0 := by
    rw [acoustic_native,hroot,mul_zero]
  have hr : radialDiagonal (criticalDensity 0) (periodicSymbol n)
      (-periodicSymbol n*s) ≠ 0 := by
    rw [radial_diagonal_restore]
    exact (add_pos critical_chi_radial_positive (mul_pos hk hsg)).ne'
  have hpd : phaseDiagonal (criticalDensity 0) (periodicSymbol n)
      (-periodicSymbol n*s) ≠ 0 := by
    rw [phase_diagonal_restore]
    exact (mul_pos hk hsg).ne'
  have hpm : phaseMinor (criticalDensity 0) (periodicSymbol n)
      (-periodicSymbol n*s) ≠ 0 := by
    rw [phase_minor_restore]
    exact (mul_pos (sq_pos_of_pos hk) hp).ne'
  obtain ⟨u,hu⟩ := native_sound_of_root critical_background
    (periodic_spatial_mode n) (axis_ripple_origin (n+3) 1)
    hk hmin hmax hdet hr hpd hpm
  exact ⟨s,u,hs,lt_trans hsε heε,hu⟩

/-- Every positive moving-receiver speed is above the infimum of actual
centered-time phase speeds on one fixed critical occupied medium. The
infimum is therefore zero for this observed live branch. -/
theorem critical_live_modes_arbitrarily_slow_speed {v : ℝ} (hv : 0 < v) :
    ∀ᶠ n in atTop, ∃ s u,
      0 < s ∧ LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (criticalDensity 0) (periodicSymbol n) s u ∧
      measuredFrequency (periodicSymbol n) s / pitch n < v := by
  have hcont := phaseSinc_continuous_zero.tendsto
  obtain ⟨δ, hδ, hphase⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Ioo_mem_nhds (by simp : (0:ℝ) < phaseSinc 0)
      (by simp : phaseSinc 0 < (2:ℝ))))
  let e := min (v^2/100) (1/4 : ℝ)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heq : e ≤ (1/4 : ℝ) := min_le_right _ _
  have hev : e ≤ v^2/100 := min_le_left _ _
  have hroots := critical_live_modes_arbitrarily_slow_rate he
  have hkbound := periodic_symbol_tendsto_zero.eventually
    (gt_mem_nhds (sq_pos_of_pos hδ))
  filter_upwards [hroots,hkbound] with n hn hkn
  obtain ⟨s,u,hs,hsₑ,hu⟩ := hn
  refine ⟨s,u,hs,hu,?_⟩
  have hk := periodic_symbol_positive n
  have hsq : 0 ≤ 6*s := by positivity
  have hspeed : Real.sqrt (6*s) < v/2 := by
    have hroot := Real.sq_sqrt hsq
    nlinarith [hev, hsₑ, sq_nonneg v]
  let x := timeStep*Real.sqrt (periodicSymbol n*s)/2
  have hxnonneg : 0 ≤ x := by dsimp [x]; positivity [time_pos]
  have hx2 : x^2 = periodicSymbol n*s/1444 := by
    dsimp [x]
    rw [show (timeStep*Real.sqrt (periodicSymbol n*s)/2)^2 =
      timeStep^2*(Real.sqrt (periodicSymbol n*s))^2/4 by ring,
      Real.sq_sqrt (mul_nonneg hk.le hs.le)]
    norm_num [timeStep]
    ring
  have hxδ : x < δ := by
    have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hsₑ heq) hk
    have hmul2 := mul_lt_mul_of_pos_right hkn (by norm_num : (0:ℝ) < 1/4)
    nlinarith [sq_pos_of_pos hδ]
  have hphase' : 0 < phaseSinc x ∧ phaseSinc x < 2 := by
    apply hphase
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hxnonneg]
    exact hxδ
  have hπ := pitch_lt_two_pi n
  have hsincpos : 0 < Real.sinc (pitch n/2) := Real.sinc_pos (by
    rw [abs_of_pos (by positivity [pitch_pos n])]
    linarith [pitch_pos n])
  have hformula := frequency_over_pitch n s hs.le
  calc
    measuredFrequency (periodicSymbol n) s / pitch n =
        Real.sqrt (6*s)*Real.sinc (pitch n/2)*phaseSinc x := by simpa [x] using hformula
    _ ≤ Real.sqrt (6*s)*phaseSinc x :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sinc_le_one _))
        hphase'.1.le
    _ < (v/2)*phaseSinc x := mul_lt_mul_of_pos_right hspeed hphase'.1
    _ < (v/2)*2 := mul_lt_mul_of_pos_left hphase'.2 (by linarith)
    _ = v := by ring

/-- The positive-frequency axis speeds carried by exact live modes on the
single critical occupied background, measured with the native centered
phase clock and lattice ruler. -/
def criticalNativeSpeeds : Set ℝ :=
  {a | ∃ n s u, 0 < s ∧
    LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
      (criticalDensity 0) (periodicSymbol n) s u ∧
    a = measuredFrequency (periodicSymbol n) s / pitch n}

/-- The exact critical medium's positive-frequency axis branch has zero,
and no positive number, as its greatest lower phase-speed bound. -/
theorem critical_native_speed_glb :
    (∀ a ∈ criticalNativeSpeeds, 0 ≤ a) ∧
    (∀ l : ℝ, (∀ a ∈ criticalNativeSpeeds, l ≤ a) → l ≤ 0) := by
  constructor
  · intro a ha
    obtain ⟨n,s,u,hs,_,rfl⟩ := ha
    have hk := periodic_symbol_positive n
    have hx : 0 ≤ timeStep*Real.sqrt (periodicSymbol n*s)/2 := by
      positivity [time_pos]
    have hfreq : 0 ≤ measuredFrequency (periodicSymbol n) s := by
      unfold measuredFrequency
      exact mul_nonneg (by positivity [time_pos]) (Real.arcsin_nonneg.mpr hx)
    exact div_nonneg hfreq (pitch_pos n).le
  · intro l hl
    by_contra hnot
    have hpos : 0 < l := lt_of_not_ge hnot
    obtain ⟨n,s,u,hs,hu,hslow⟩ :=
      (critical_live_modes_arbitrarily_slow_speed hpos).exists
    have hmem : measuredFrequency (periodicSymbol n) s / pitch n ∈
        criticalNativeSpeeds := ⟨n,s,u,hs,hu,rfl⟩
    linarith [hl _ hmem]

/-- Checking every other positive-frequency branch cannot raise the
critical medium's zero spectral infimum: this verified axis branch is
already included. This makes no claim that the other branches are stable. -/
theorem critical_extended_positive_spectrum_glb {S : Set ℝ}
    (hinclude : criticalNativeSpeeds ⊆ S)
    (hpositive : ∀ a ∈ S, 0 ≤ a) :
    (∀ a ∈ S, 0 ≤ a) ∧
    (∀ l : ℝ, (∀ a ∈ S, l ≤ a) → l ≤ 0) := by
  refine ⟨hpositive,?_⟩
  intro l hl
  exact critical_native_speed_glb.2 l (fun a ha => hl a (hinclude ha))

/-- On the fixed critical medium, every positive receiver speed has an
exact live first-variation mode with negative moving phase rate on
sufficiently large periodic boxes. -/
theorem critical_any_positive_receiver_negative {v : ℝ} (hv : 0 < v) :
    ∀ᶠ n in atTop, ∃ s u,
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (criticalDensity 0) (periodicSymbol n) s u ∧
      measuredFrequency (periodicSymbol n) s - v*pitch n < 0 := by
  filter_upwards [critical_live_modes_arbitrarily_slow_speed hv] with n hn
  obtain ⟨s,u,_,hu,hslow⟩ := hn
  refine ⟨s,u,hu,?_⟩
  exact sub_neg.mpr ((div_lt_iff₀ (pitch_pos n)).mp hslow)

end
end C19Landau
