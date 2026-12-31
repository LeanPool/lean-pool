/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.LiveHistory

/-! # Long and short density ripples on one periodic lattice -/
@[expose] public section
namespace C19Jeans

open BigOperators C19Core.CoarseGraining LeanDirac Complex
noncomputable section

/-- Real part of a periodic C19 character along one cube axis. -/
def axisRipple (N : ℕ) [NeZero N] (m : ℕ) (i : PeriodicCubicSite N) : ℝ :=
  (axisWave N i ^ m).re

theorem axis_ripple_origin (N : ℕ) [NeZero N] (m : ℕ) : axisRipple N m 0 = 1 := by
  simp [axisRipple, axisWave]

theorem axis_ripple_mode (N : ℕ) [NeZero N] (m : ℕ) :
    SpatialMode (periodicC19Geometry N) (axisStencilRate (m*axisAngle N)/2) (axisRipple N m) := by
  intro i
  let w := fun j => axisWave N j ^ m
  have h := congrArg Complex.reCLM (axisWave_power_stencil N m i)
  simp only [spectralRulerForce, map_sum, map_smul, map_sub] at h
  rw [show -2*(axisStencilRate (m*axisAngle N)/2) = -axisStencilRate (m*axisAngle N) by ring]
  apply Complex.ext
  · simpa [axisRipple, w, spectralRulerForce, Complex.real_smul, Finset.sum_apply,
      Complex.re_sum, Complex.mul_re] using h
  · simp [axisRipple, spectralRulerForce, Complex.real_smul, Complex.im_sum,
      Complex.mul_im]

theorem long_spatial_mode : SpatialMode (periodicC19Geometry 12) 6 (axisRipple 12 2) := by
  convert axis_ripple_mode 12 2 using 1
  norm_num [axisStencilRate, axisAngle, show (2:ℝ)*(2*Real.pi/12) = Real.pi/3 by ring,
    Real.cos_pi_div_three]

theorem short_spatial_mode : SpatialMode (periodicC19Geometry 12) 12 (axisRipple 12 3) := by
  convert axis_ripple_mode 12 3 using 1
  norm_num [axisStencilRate, axisAngle, show (3:ℝ)*(2*Real.pi/12) = Real.pi/2 by ring,
    Real.cos_pi_div_two]

theorem nonconstant_mode {Site : Type} {g : C19Lattice Site} {k : ℝ} {φ : Site → ℝ}
    (hm : SpatialMode g k φ) (hk : k ≠ 0) (origin : Site) (hφ : φ origin = 1) :
    ∃ i, φ i ≠ φ origin := by
  by_contra! hf
  have he : (fun j => (φ j : ℂ)) = fun _ => 1 := by funext j; simp [hf j, hφ]
  have hz := hm origin
  rw [he, stencil_const, hφ, ofReal_one, mul_one] at hz
  exact hk (by exact_mod_cast (show k = 0 by linarith [Complex.ofReal_injective hz.symm]))

/-- Exact histories whose onsite matter density derivative is the specified ripple. -/
def DensityWitness (m : ℕ) (u : ℕ → Components ℝ) : Prop :=
  (∀ x n,
    let a := nativeModeHistory (periodicC19Geometry 12) 289 (axisRipple 12 m) u x
    let q := fun j => carrierLayer (carrier 289 ^ j) (layer (a j).1 (a j).2)
    LeanGauge.advance timeStep (c19Bond (periodicC19Geometry 12)) (q n) (q (n+1)) = q (n+2)) ∧
  (∀ n i, HasDerivAt (fun x => normSq (carrier 289 ^ n *
    (nativeModeHistory (periodicC19Geometry 12) 289 (axisRipple 12 m) u x n).1 i))
      (2*matterAmplitude 289*(u n).matterRadial*axisRipple 12 m i) 0)

/-- At the reference site the prepared ripple also changes the live χ amplitude. -/
def RegulatorWitness (m : ℕ) (u : ℕ → Components ℝ) : Prop :=
  ∃ d : ℂ, d.re ≠ 0 ∧
    HasDerivAt (fun x =>
      (nativeModeHistory (periodicC19Geometry 12) 289 (axisRipple 12 m) u x 0).2 0)
      d 0

theorem density_witness {k : ℝ} {m : ℕ}
    (hm : SpatialMode (periodicC19Geometry 12) k (axisRipple 12 m))
    {u : ℕ → Components ℝ} (hu : ∀ n, RippleRows 289 k u n) : DensityWitness m u :=
  ⟨perturbed_history_exact (periodicC19Geometry 12) occupied_seed (axisRipple 12 m) u,
    exact_density_response occupied_seed hm u hu⟩

theorem regulator_witness (m : ℕ) (u : ℕ → Components ℝ) (hu : (u 0).chiRadial ≠ 0) :
    RegulatorWitness m u := by
  refine ⟨complexChi (u 0), hu, ?_⟩
  simp only [nativeModeHistory]
  have h := (initial_mode_derivative 289 (axisRipple 12 m) (u 0) 0).2
  simpa only [axis_ripple_origin, ofReal_one, mul_one] using h

theorem mode_history_of_root {k d : ℝ} {z : ℂ} (hk : k = 6 ∨ k = 12)
    (hd : -(1 / 2 : ℝ) ≤ d) (hdet : determinant 289 k d = 0) (hz : MultiplierLaw d z) :
    ∃ u : ℕ → Components ℝ, (∀ n, RippleRows 289 k u n) ∧ (u 0).chiRadial ≠ 0 ∧
      ∀ n, (u n).matterRadial = (z^n).re := by
  obtain ⟨hr, hp, hm⟩ := seed_nonsingular hk hd
  let u := eigenComponents 289 k d (temporalOdd d z)
  refine ⟨realHistory z u,
    fun n => ripple_rows_of_modes hz
      (modal_rows_of_det occupied_seed hz hdet hr.ne' hp.ne' hm.ne') n,
    ?_, fun n => by simp [realHistory, u, eigenComponents]⟩
  have hk₀ : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have h₁ : 0 < matterAmplitude 289 :=
    Real.sqrt_pos.mpr (occupation_pos occupied_seed.belowVacuum)
  have h₂ : 0 < chiAmplitude 289 := Real.sqrt_pos.mpr occupied_seed.positive
  have hmix : 0 < realMix 289 k := by unfold realMix gamma; positivity
  have hq : (-(realMix 289 k)/(radialDiagonal 289 k d) : ℝ) ≠ 0 :=
    (div_neg_of_neg_of_pos (neg_neg_of_pos hmix) hr).ne
  simpa [realHistory, u, eigenComponents, ← ofReal_div, ← ofReal_neg] using hq

theorem unit_multiplier_bounded {z : ℂ} (hz : normSq z = 1) (n : ℕ) :
    |(z^n).re| ≤ 1 := by
  have hsq : normSq (z^n) = 1 := by rw [map_pow, hz, one_pow]
  have hn : ‖z^n‖ = 1 := by
    rw [normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (z^n)]
  exact hn ▸ Complex.abs_re_le_norm (z^n)

/-- The same exact occupied orbit admits growth and a distinct bounded oscillation
in the first variation of the native matter density. -/
theorem native_jeans_pair :
    (∀ n, LeanGauge.advance timeStep (c19Bond (periodicC19Geometry 12))
      (history 289 n) (history 289 (n+1)) = history 289 (n+2)) ∧
    (∃ (growth : ℝ) (u : ℕ → Components ℝ), 1 < growth ∧
      DensityWitness 2 u ∧ RegulatorWitness 2 u ∧ ∀ n, (u n).matterRadial = growth^n) ∧
    (∃ (z : ℂ) (u : ℕ → Components ℝ), normSq z = 1 ∧ z.re < 1 ∧
      DensityWitness 3 u ∧ RegulatorWitness 3 u ∧
      ∀ n, (u n).matterRadial = (z^n).re ∧ |(u n).matterRadial| ≤ 1) := by
  refine ⟨exact_history (periodicC19Geometry 12) occupied_seed, ?_, ?_⟩
  · obtain ⟨d, hd, hdet⟩ := long_wave_root
    obtain ⟨hz, hg⟩ := real_multiplier_law hd.1
    obtain ⟨u, hu, hχ, hread⟩ := mode_history_of_root (Or.inl rfl) (by linarith [hd.1]) hdet hz
    refine ⟨(realMultiplier d).re, u, hg, density_witness long_spatial_mode hu,
      regulator_witness 2 u hχ, ?_⟩
    intro n
    rw [hread]
    unfold realMultiplier
    rw [← ofReal_pow, ofReal_re, ofReal_re]
  · obtain ⟨d, hd, hdet⟩ := short_wave_root
    obtain ⟨hz, hn, hre⟩ := unit_multiplier_law hd.1 hd.2
    obtain ⟨u, hu, hχ, hread⟩ := mode_history_of_root (Or.inr rfl) hd.1.le hdet hz
    exact ⟨unitMultiplier d, u, hn, hre, density_witness short_spatial_mode hu,
      regulator_witness 3 u hχ,
      fun n => ⟨hread n, (hread n).symm ▸ unit_multiplier_bounded hn n⟩⟩

end
end C19Jeans
