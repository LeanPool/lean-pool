/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.AcousticPolynomial

/-! # Two simple acoustic roots on one occupied background -/

@[expose] public section
namespace C19Bogoliubov

open C19Jeans C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- Tight rational enclosure for the smaller squared acoustic slope. -/
def slowBand : Set ℝ := Ioo (64/1000) (65/1000)

/-- Tight rational enclosure for the larger squared acoustic slope. -/
def fastBand : Set ℝ := Ioo (2486/1000) (2487/1000)

/-- A simple acoustic root with a sign-isolating interval. -/
structure IsolatedSlope (lo hi s : ℝ) : Prop where
  /-- The root is strictly inside its enclosure. -/
  interior : s ∈ Ioo lo hi
  /-- The limiting coupled polynomial vanishes at the indicated rate. -/
  root : acousticLimit seed s = 0
  /-- The derivative has the same nonzero sign throughout the enclosure. -/
  difference_sign : (∀ x ∈ Ioo lo hi, effectiveInertia seed*(x+s)-linearCoefficient seed < 0) ∨
    (∀ x ∈ Ioo lo hi, 0 < effectiveInertia seed*(x+s)-linearCoefficient seed)

theorem seed_effective_inertia_bounds : 9 < effectiveInertia seed ∧ effectiveInertia seed < 10 := by
  constructor <;> norm_num [effectiveInertia, carrierCos, carrierSinSq, centeredPhaseRateSq,
    timeFactor, timeStep, seed, restRate, occupation, calibrationWell, chiRadial,
    wellSlope, radialRest]

theorem seed_linear_bounds : 25 < linearCoefficient seed ∧ linearCoefficient seed < 27 := by
  constructor <;> norm_num [linearCoefficient, effectiveInertia, carrierCos, carrierSinSq,
    centeredPhaseRateSq, timeFactor, timeStep, seed, restRate, occupation, calibrationWell,
    chiRadial, wellSlope, radialRest, regulatorStiffness, matterStiffness, gamma]

theorem seed_stiffness_bounds : 247/100 < regulatorStiffness seed ∧
    regulatorStiffness seed < 248/100 := by
  constructor <;> norm_num [regulatorStiffness, seed, occupation, calibrationWell, gamma]

theorem seed_chi_radial_bound : 1 < chiRadial seed := by
  norm_num [chiRadial, wellSlope, seed]

theorem seed_carrier_sine_positive : 0 < carrierSinSq seed := by
  norm_num [carrierSinSq, centeredPhaseRateSq, timeStep, seed, restRate, occupation,
    calibrationWell]

/-- The target roots are bracketed by exact rational signs of the native limit. -/
theorem seed_bracket_signs :
    (0 < acousticLimit seed (64/1000) ∧ acousticLimit seed (65/1000) < 0) ∧
    (acousticLimit seed (2486/1000) < 0 ∧ 0 < acousticLimit seed (2487/1000)) := by
  constructor <;> constructor <;>
    norm_num [acousticLimit, linearCoefficient, effectiveInertia, carrierCos, carrierSinSq,
      centeredPhaseRateSq, timeFactor, timeStep, seed, restRate, occupation, calibrationWell,
      chiRadial, wellSlope, radialRest, regulatorStiffness, matterStiffness, mixingSquared, gamma]

theorem acoustic_limit_continuous (b : ℝ) : Continuous (acousticLimit b) := by
  unfold acousticLimit
  fun_prop

theorem open_root_of_signs {f : ℝ → ℝ} (hf : Continuous f)
    {l r : ℝ} (hlr : l < r) (hl : f l < 0) (hr : 0 < f r) :
    ∃ s ∈ Ioo l r, f s = 0 := by
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc hlr.le hf.continuousOn ⟨hl.le, hr.le⟩
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hzero⟩
  · rintro rfl
    exact hl.ne hzero
  · rintro rfl
    exact hr.ne hzero.symm

theorem slow_slope_exists : ∃ s, IsolatedSlope (64/1000) (65/1000) s := by
  obtain ⟨s, hs, hz⟩ := open_root_of_signs (f := fun x => -acousticLimit seed x)
    ((acoustic_limit_continuous seed).neg) (by norm_num)
    (neg_lt_zero.mpr seed_bracket_signs.1.1) (neg_pos.mpr seed_bracket_signs.1.2)
  refine ⟨s, hs, neg_eq_zero.mp hz, Or.inl ?_⟩
  intro x hx
  have hs₀ : 0 < x+s := by linarith [hs.1, hx.1]
  have hxs : x+s < 1 := by linarith [hs.2, hx.2]
  have h := mul_lt_mul_of_pos_right seed_effective_inertia_bounds.2 hs₀
  linarith [seed_linear_bounds.1]

theorem fast_slope_exists : ∃ s, IsolatedSlope (2486/1000) (2487/1000) s := by
  obtain ⟨s, hs, hz⟩ := open_root_of_signs (acoustic_limit_continuous seed) (by norm_num)
    seed_bracket_signs.2.1 seed_bracket_signs.2.2
  refine ⟨s, hs, hz, Or.inr ?_⟩
  intro x hx
  have hs₀ : 0 < x+s := by linarith [hs.1, hx.1]
  have hxs : 4 < x+s := by linarith [hs.1, hx.1]
  have h := mul_lt_mul_of_pos_right seed_effective_inertia_bounds.1 hs₀
  linarith [seed_linear_bounds.2]

theorem isolated_slope_unique {l r s t : ℝ} (hs : IsolatedSlope l r s)
    (ht : t ∈ Ioo l r) (hz : acousticLimit seed t = 0) : t = s := by
  have h := limiting_difference seed t s
  rw [hz, hs.root, sub_self] at h
  rcases hs.difference_sign with hn | hp
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (hn t ht).ne)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (hp t ht).ne')

/-- Both limiting slopes are picked by the action polynomial and independent enclosures. -/
theorem two_acoustic_slopes :
    ∃ slow fast, IsolatedSlope (64/1000) (65/1000) slow ∧
      IsolatedSlope (2486/1000) (2487/1000) fast ∧ 0 < slow ∧ slow < fast := by
  obtain ⟨slow, hs⟩ := slow_slope_exists
  obtain ⟨fast, hf⟩ := fast_slope_exists
  exact ⟨slow, fast, hs, hf, by linarith [hs.interior.1],
    by linarith [hs.interior.2, hf.interior.1]⟩

theorem persistent_root {l r s eps : ℝ} (hs : IsolatedSlope l r s) (he : 0 < eps) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∃ u, u ∈ Ioo l r ∧ |u-s| < eps ∧ acoustic seed k u = 0 := by
  let δ := min (eps/2) (min ((s-l)/2) ((r-s)/2))
  have hδ : 0 < δ := by
    have hl := hs.interior.1
    have hr := hs.interior.2
    unfold δ
    simp only [lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hδe : δ ≤ eps/2 := min_le_left _ _
  have hδl : δ ≤ (s-l)/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδr : δ ≤ (r-s)/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let a := s-δ
  let b := s+δ
  have ha : a ∈ Ioo l r := ⟨by dsimp [a]; linarith [hs.interior.1],
    by dsimp [a]; linarith [hs.interior.2]⟩
  have hb : b ∈ Ioo l r := ⟨by dsimp [b]; linarith [hs.interior.1],
    by dsimp [b]; linarith [hs.interior.2]⟩
  have hab : a < b := by dsimp [a,b]; linarith
  have hlaw (x : ℝ) :
      acoustic seed 0 x =
        radialRest seed*((x-s)*(effectiveInertia seed*(x+s)-linearCoefficient seed)) := by
    rw [acoustic_at_zero seed_rest_positive.ne']
    have hh := limiting_difference seed x s
    rw [hs.root, sub_zero] at hh
    rw [hh]
  have read_a : Tendsto (fun k => acoustic seed k a) (𝓝 0) (𝓝 (acoustic seed 0 a)) :=
    (acoustic_continuous_space seed a).continuousAt
  have read_b : Tendsto (fun k => acoustic seed k b) (𝓝 0) (𝓝 (acoustic seed 0 b)) :=
    (acoustic_continuous_space seed b).continuousAt
  have assemble (u : ℝ) (hu : u ∈ Ioo a b) :
      u ∈ Ioo l r ∧ |u - s| < eps := by
    have hul : a < u := hu.1
    have hur : u < b := hu.2
    refine ⟨⟨lt_trans ha.1 hul, lt_trans hur hb.2⟩, abs_lt.mpr ?_⟩
    dsimp [a,b] at hul hur
    exact ⟨by linarith, by linarith⟩
  rcases hs.difference_sign with hn | hp
  · have left : 0 < acoustic seed 0 a := by
      rw [hlaw]
      exact mul_pos seed_rest_positive (mul_pos_of_neg_of_neg (by dsimp [a]; linarith) (hn a ha))
    have right : acoustic seed 0 b < 0 := by
      rw [hlaw]
      exact mul_neg_of_pos_of_neg seed_rest_positive
        (mul_neg_of_pos_of_neg (by dsimp [b]; linarith) (hn b hb))
    filter_upwards [read_a.eventually (lt_mem_nhds left), read_b.eventually (gt_mem_nhds right)]
      with k hka hkb
    obtain ⟨u, hu, hz⟩ := open_root_of_signs ((acoustic_continuous_rate seed k).neg)
      hab (neg_lt_zero.mpr hka) (neg_pos.mpr hkb)
    exact ⟨u, (assemble u hu).1, (assemble u hu).2, neg_eq_zero.mp hz⟩
  · have left : acoustic seed 0 a < 0 := by
      rw [hlaw]
      exact mul_neg_of_pos_of_neg seed_rest_positive
        (mul_neg_of_neg_of_pos (by dsimp [a]; linarith) (hp a ha))
    have right : 0 < acoustic seed 0 b := by
      rw [hlaw]
      exact mul_pos seed_rest_positive (mul_pos (by dsimp [b]; linarith) (hp b hb))
    filter_upwards [read_a.eventually (gt_mem_nhds left), read_b.eventually (lt_mem_nhds right)]
      with k hka hkb
    obtain ⟨u, hu, hz⟩ := open_root_of_signs (acoustic_continuous_rate seed k) hab hka hkb
    exact ⟨u, (assemble u hu).1, (assemble u hu).2, hz⟩

end
end C19Bogoliubov
