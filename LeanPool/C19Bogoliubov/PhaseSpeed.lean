/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.PeriodicModes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Convergent exact branches and frequency measured by phase -/

@[expose] public section
namespace C19Bogoliubov

open Complex LeanDirac C19Jeans C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- Exact normalized centered roots on a closed interval. -/
def rootsIn (l r : ℝ) (f : ℝ → ℝ) : Set ℝ := Icc l r ∩ {s | f s=0}

theorem rootsIn_compact (l r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IsCompact (rootsIn l r f) := by
  unfold rootsIn
  exact isCompact_Icc.inter_right (isClosed_eq hf continuous_const)

theorem nearest_root_exists (l r target : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h : (rootsIn l r f).Nonempty) :
    ∃ s ∈ rootsIn l r f, IsMinOn (fun x => |x-target|) (rootsIn l r f) s :=
  (rootsIn_compact l r hf).exists_isMinOn h (by fun_prop)

/-- Select the exact root closest to the limiting slope when the interval is nonempty. -/
def nearestRoot (l r target : ℝ) (f : ℝ → ℝ) (hf : Continuous f) : ℝ := by
  classical
  exact if h : (rootsIn l r f).Nonempty then
    Classical.choose (nearest_root_exists l r target hf h) else target

theorem nearest_root_spec {l r target : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : (rootsIn l r f).Nonempty) :
    nearestRoot l r target f hf ∈ rootsIn l r f ∧
      IsMinOn (fun x => |x-target|) (rootsIn l r f) (nearestRoot l r target f hf) := by
  unfold nearestRoot
  rw [dite_eq_left h]
  exact Classical.choose_spec (nearest_root_exists l r target hf h)

/-- Closest exact root on the fixed, prepared medium. -/
def seedRoot (l r s k : ℝ) : ℝ :=
  nearestRoot l r s (acoustic seed k) (acoustic_continuous_rate seed k)

theorem nearest_root_tendsto {l r s : ℝ} (hs : IsolatedSlope l r s) :
    Tendsto (seedRoot l r s) (𝓝 0) (𝓝 s) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [persistent_root hs hε] with k hk
  obtain ⟨u, hu, huε, huz⟩ := hk
  have hu' : u ∈ rootsIn l r (acoustic seed k) := ⟨⟨hu.1.le,hu.2.le⟩,huz⟩
  have hmin := (nearest_root_spec (target := s) (acoustic_continuous_rate seed k) ⟨u,hu'⟩).2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hmin hu') huε

theorem nearest_root_eventual {l r s : ℝ} (hs : IsolatedSlope l r s) :
    ∀ᶠ k in 𝓝 (0:ℝ), seedRoot l r s k ∈ Ioo l r ∧
      acoustic seed k (seedRoot l r s k) = 0 := by
  have hband := (nearest_root_tendsto hs).eventually (Ioo_mem_nhds hs.interior.1 hs.interior.2)
  filter_upwards [hband,persistent_root hs (by norm_num : (0:ℝ)<1)] with k hk hex
  obtain ⟨u,hu,_,huz⟩ := hex
  have hu' : u ∈ rootsIn l r (acoustic seed k) := ⟨⟨hu.1.le,hu.2.le⟩,huz⟩
  exact ⟨hk,(nearest_root_spec (target := s) (acoustic_continuous_rate seed k) ⟨u,hu'⟩).1.2⟩

/-- The exact selected root on the fundamental axis wave of each periodic box. -/
def periodicRoot (l r s : ℝ) (n : ℕ) : ℝ := seedRoot l r s (periodicSymbol n)

theorem periodic_root_tendsto {l r s : ℝ} (hs : IsolatedSlope l r s) :
    Tendsto (periodicRoot l r s) atTop (𝓝 s) :=
  (nearest_root_tendsto hs).comp periodic_symbol_tendsto_zero

theorem periodic_root_exact {l r s : ℝ} (hs : IsolatedSlope l r s) :
    ∀ᶠ n in atTop, periodicRoot l r s n ∈ Ioo l r ∧
      acoustic seed (periodicSymbol n) (periodicRoot l r s n) = 0 :=
  periodic_symbol_tendsto_zero.eventually (nearest_root_eventual hs)

/-- Angular frequency from the native centered step ratio on its positive phase branch. -/
def measuredFrequency (k s : ℝ) : ℝ :=
  (2/timeStep)*Real.arcsin (timeStep*Real.sqrt (k*s)/2)

/-- Continuous extension of the inverse sine phase divided by its argument. -/
def phaseSinc (x : ℝ) : ℝ := dslope Real.arcsin 0 x

theorem arcsin_at_zero_derivative : HasDerivAt Real.arcsin 1 0 := by
  simpa using (Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num))

@[simp] theorem phaseSinc_zero : phaseSinc 0 = 1 := by
  unfold phaseSinc
  rw [dslope_same, arcsin_at_zero_derivative.deriv]

theorem phaseSinc_continuous_zero : ContinuousAt phaseSinc 0 :=
  continuousAt_dslope_same.mpr arcsin_at_zero_derivative.differentiableAt

theorem phaseSinc_mul (x : ℝ) : phaseSinc x*x = Real.arcsin x := by
  by_cases h : x=0
  · simp [h]
  simp [phaseSinc, dslope, slope_def_field, h]

theorem time_pos : 0 < timeStep := by norm_num [timeStep]

theorem frequency_identity (k s : ℝ) :
    measuredFrequency k s =
      Real.sqrt (k*s)*phaseSinc (timeStep*Real.sqrt (k*s)/2) := by
  unfold measuredFrequency
  rw [← phaseSinc_mul]
  field_simp [time_pos.ne']

theorem temporal_phase_cos {k s : ℝ} (hks : 0 < k * s) (hsmall : k * s < 1 / 2) :
    Real.cos (timeStep*measuredFrequency k s) = (tone k s).re := by
  let a := timeStep*Real.sqrt (k*s)/2
  have ha : 0 ≤ a := by dsimp [a]; positivity [time_pos]
  have ha' : a^2 = timeStep^2*k*s/4 := by
    dsimp [a]
    rw [show (timeStep*Real.sqrt (k*s)/2)^2 =
      timeStep^2*(Real.sqrt (k*s))^2/4 by ring, Real.sq_sqrt hks.le]
    ring
  have ha₁ : a ≤ 1 := by
    have he : a^2 < 1 := by rw [ha']; norm_num [timeStep]; nlinarith
    nlinarith
  rw [tone_real, show timeStep*measuredFrequency k s = 2*Real.arcsin a by
    unfold measuredFrequency a
    field_simp [time_pos.ne']]
  rw [Real.cos_two_mul', Real.sin_arcsin (by linarith) ha₁, ha']
  have he := Real.sin_sq_add_cos_sq (Real.arcsin a)
  rw [Real.sin_arcsin (by linarith) ha₁, ha'] at he
  linarith

theorem positive_principal_phase {k s : ℝ} (hks : 0 < k * s) (hsmall : k * s < 1 / 2) :
    timeStep*measuredFrequency k s ∈ Ioo 0 Real.pi := by
  let a := timeStep*Real.sqrt (k*s)/2
  have ht : 0 < a := by dsimp [a]; positivity [time_pos]
  have h₁ : a^2 = timeStep^2*(k*s)/4 := by
    dsimp [a]
    rw [show (timeStep*Real.sqrt (k*s)/2)^2 = timeStep^2*(Real.sqrt (k*s))^2/4 by ring,
      Real.sq_sqrt hks.le]
  have ha : a < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [h₁]
    norm_num [timeStep]
    nlinarith
  have hphase : timeStep*measuredFrequency k s = 2*Real.arcsin a := by
    unfold measuredFrequency a
    field_simp [time_pos.ne']
  rw [hphase]
  exact ⟨by linarith [Real.arcsin_pos.mpr ht], by linarith [Real.arcsin_lt_pi_div_two.mpr ha]⟩

theorem frequency_over_pitch (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    measuredFrequency (periodicSymbol n) s / pitch n =
      Real.sqrt (6*s)*Real.sinc (pitch n/2)*
        phaseSinc (timeStep*Real.sqrt (periodicSymbol n*s)/2) := by
  have hp := pitch_pos n
  have hπ := pitch_lt_two_pi n
  have hsi : 0 < Real.sinc (pitch n/2) := Real.sinc_pos (by
    rw [abs_of_pos (by positivity)]
    linarith)
  have hx : Real.sqrt (periodicSymbol n*s) =
      pitch n*Real.sqrt (6*s)*Real.sinc (pitch n/2) := by
    rw [periodic_symbol_identity]
    have he : pitch n^2*(6*Real.sinc (pitch n/2)^2)*s =
        pitch n^2*((6*s)*Real.sinc (pitch n/2)^2) := by ring
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (by positivity),
      Real.sqrt_sq hp.le,Real.sqrt_sq hsi.le]
    ring
  rw [frequency_identity]
  nth_rw 1 [hx]
  field_simp [hp.ne']

theorem acoustic_phase_speed {l r s : ℝ} (hs : IsolatedSlope l r s) (hl : 0 < l) :
    Tendsto (fun n => measuredFrequency (periodicSymbol n) (periodicRoot l r s n) / pitch n)
      atTop (𝓝 (Real.sqrt (6*s))) := by
  have hu := periodic_root_tendsto hs
  have hku : Tendsto (fun n => periodicSymbol n*periodicRoot l r s n) atTop (𝓝 0) := by
    simpa using periodic_symbol_tendsto_zero.mul hu
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hku)
  have hz : Tendsto (fun n => timeStep*Real.sqrt (periodicSymbol n*periodicRoot l r s n)/2)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := timeStep)).mul hsqrt).div_const (2:ℝ)
  have ha := phaseSinc_continuous_zero.tendsto.comp hz
  have hsinc := Real.continuous_sinc.continuousAt.tendsto.comp (pitch_tendsto_zero.div_const (2:ℝ))
  have h₀ := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (6:ℝ))).mul hu)
  have hlim : Tendsto (fun n => Real.sqrt (6*periodicRoot l r s n)*
      Real.sinc (pitch n/2)*
        phaseSinc (timeStep*Real.sqrt (periodicSymbol n*periodicRoot l r s n)/2))
      atTop (𝓝 (Real.sqrt (6*s))) := by simpa using (h₀.mul hsinc).mul ha
  refine hlim.congr' ?_
  filter_upwards [periodic_root_exact hs] with n hn
  exact (frequency_over_pitch n _ (le_trans hl.le hn.1.1.le)).symm

theorem slow_speed_enclosure {s : ℝ} (hs : s ∈ slowBand) :
    619/1000 < Real.sqrt (6*s) ∧ Real.sqrt (6*s) < 625/1000 := by
  change (64/1000 : ℝ) < s ∧ s < 65/1000 at hs
  have hp : 0 ≤ 6*s := by linarith [hs.1]
  have h := Real.sq_sqrt hp
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [h]
    norm_num
    nlinarith [hs.1]
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [h]
    norm_num
    linarith [hs.2]

theorem fast_speed_enclosure {s : ℝ} (hs : s ∈ fastBand) :
    3862/1000 < Real.sqrt (6*s) ∧ Real.sqrt (6*s) < 3863/1000 := by
  change (2486/1000 : ℝ) < s ∧ s < 2487/1000 at hs
  have hp : 0 ≤ 6*s := by linarith [hs.1]
  have h := Real.sq_sqrt hp
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [h]
    norm_num
    nlinarith [hs.1]
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [h]
    norm_num
    linarith [hs.2]

/-- Two exact live density branches on the fixed preparation have different phase speeds. -/
theorem two_matter_sound_speeds :
    ∃ slow fast : ℝ,
      Real.sqrt (6*slow) ∈ Ioo (619/1000) (625/1000) ∧
      Real.sqrt (6*fast) ∈ Ioo (3862/1000) (3863/1000) ∧
      Tendsto (fun n => measuredFrequency (periodicSymbol n)
        (periodicRoot (64/1000) (65/1000) slow n)/pitch n) atTop (𝓝 (Real.sqrt (6*slow))) ∧
      Tendsto (fun n => measuredFrequency (periodicSymbol n)
        (periodicRoot (2486/1000) (2487/1000) fast n)/pitch n) atTop (𝓝 (Real.sqrt (6*fast))) ∧
      (∀ᶠ n in atTop, ∃ u v,
        LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0 seed (periodicSymbol n)
          (periodicRoot (64/1000) (65/1000) slow n) u ∧
        LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0 seed (periodicSymbol n)
          (periodicRoot (2486/1000) (2487/1000) fast n) v) := by
  obtain ⟨slow,hs⟩ := slow_slope_exists
  obtain ⟨fast,hf⟩ := fast_slope_exists
  refine ⟨slow,fast,slow_speed_enclosure hs.interior,fast_speed_enclosure hf.interior,
    acoustic_phase_speed hs (by norm_num),acoustic_phase_speed hf (by norm_num),?_⟩
  filter_upwards [periodic_root_exact hs,periodic_root_exact hf,periodic_small_symbol]
    with n hslow hfast hk
  obtain ⟨u,hu⟩ := exact_sound (periodic_spatial_mode n) (axis_ripple_origin (n+3) 1)
    hk (Or.inl hslow.1) hslow.2
  obtain ⟨v,hv⟩ := exact_sound (periodic_spatial_mode n) (axis_ripple_origin (n+3) 1)
    hk (Or.inr hfast.1) hfast.2
  exact ⟨u,v,hu,hv⟩

end
end C19Bogoliubov
