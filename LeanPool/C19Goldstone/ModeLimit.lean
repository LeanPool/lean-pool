/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.Kernel

/-! # Finite-pitch eigenvector direction -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Complex Filter Set
open scoped Topology
noncomputable section

/-- The odd temporal factor at spatial symbol `k` and slope `s`. -/
def oddFactor (k s : ℝ) : ℂ := temporalOdd (-k * s) (tone k s)

/-- Scaling by the native odd temporal factor removes the singular amplitude
normalization in the published eigenvector chart. -/
def scaledEigen (k s : ℝ) : Components ℂ :=
  let f := oddFactor k s
  let v := eigenComponents seed k (-k * s) f
  ⟨f * v.matterRadial, f * v.matterAngular, f * v.chiRadial, f * v.chiAngular⟩

theorem odd_factor_sq {k s : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand) :
    oddFactor k s ^ 2 =
      ((-k * s * (timeFactor - k * s) : ℝ) : ℂ) := by
  have hz := (tone_laws hk hs).1
  have h := odd_sq hz
  have he : -k * s * (timeFactor - k * s) = -k * s * (4 / timeStep ^ 2 + -k * s) := by
    unfold timeFactor
    ring
  change temporalOdd (-k * s) (tone k s) ^ 2 = _
  rw [he]
  exact h

/-- The scaled eigenvector's matter phase component has a regular formula
at zero pitch. This identity is from the exact native modal matrix, not an
inserted phase readout. -/
theorem scaled_matter_angular_identity {k s : ℝ}
    (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand)
    (hp : phaseBlock seed s ≠ 0) :
    (scaledEigen k s).matterAngular =
      ((carrier seed).im : ℂ) *
        ((s * (timeFactor - k * s) : ℝ) : ℂ) *
        (regulatorGap seed s : ℂ) / (phaseBlock seed s : ℂ) := by
  have hf := odd_factor_sq hk hs
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.1.ne'
  have hp0 : (phaseBlock seed s : ℂ) ≠ 0 := by exact_mod_cast hp
  simp only [scaledEigen, eigenComponents, phase_diagonal_restore,
    phase_minor_restore]
  push_cast
  field_simp [hk0, hp0]
  push_cast at hf
  linear_combination -((carrier seed).im : ℂ) * (regulatorGap seed s : ℂ) * hf

/-- The centered carrier multiplier varies continuously with its native
squared rate; this includes its zero-rate endpoint. -/
theorem carrier_multiplier_continuous : Continuous (harmonicPhaseStep timeStep) := by
  have he (K : ℝ) : harmonicPhaseStep timeStep K =
      ((1 - timeStep ^ 2 * K / 2 : ℝ) : ℂ) +
        ((timeStep * Real.sqrt (centeredPhaseRateSq timeStep K) : ℝ) : ℂ) * I := by
    simpa only [harmonicPhaseStep] using (Complex.re_add_im (harmonicPhaseStep timeStep K)).symm
  change Continuous (fun K : ℝ => harmonicPhaseStep timeStep K)
  simp_rw [he]
  simp only [centeredPhaseRateSq]
  fun_prop

theorem odd_factor_tendsto_zero {l r s : ℝ} (hs : IsolatedSlope l r s) :
    Tendsto (fun n => oddFactor (periodicSymbol n) (periodicRoot l r s n))
      atTop (𝓝 0) := by
  have hrate : Tendsto (fun n => periodicSymbol n * periodicRoot l r s n)
      atTop (𝓝 0) := by
    simpa using periodic_symbol_tendsto_zero.mul (periodic_root_tendsto hs)
  have hcarrier : Tendsto (fun n => tone (periodicSymbol n) (periodicRoot l r s n))
      atTop (𝓝 (1 : ℂ)) := by
    have h := carrier_multiplier_continuous.continuousAt.tendsto.comp hrate
    have hzero : harmonicPhaseStep timeStep 0 = (1 : ℂ) := by
      apply Complex.ext <;> simp [harmonicPhaseStep, centeredPhaseRateSq]
    simpa only [Function.comp_def, tone, unitMultiplier, neg_mul, neg_neg, hzero] using h
  have hd : Tendsto (fun n => -periodicSymbol n * periodicRoot l r s n)
      atTop (𝓝 0) := by simpa using hrate.neg
  have hf : ContinuousAt (fun p : ℝ × ℂ => temporalOdd p.1 p.2) (0, 1) := by
    unfold temporalOdd
    fun_prop (disch := norm_num [timeStep])
  have h := hf.tendsto.comp (hd.prodMk_nhds hcarrier)
  have hzero : temporalOdd 0 (1 : ℂ) = 0 := by norm_num [temporalOdd, timeStep]
  simpa only [Function.comp_def, oddFactor, hzero] using h

/-- The regularized matter-phase amplitude on the finite-pitch branch. -/
def regularMatterPhase (k s : ℝ) : ℝ :=
  s * (timeFactor - k * s) * regulatorGap seed s / phaseBlock seed s

theorem regular_matter_phase_limit {l r s : ℝ} (hs : IsolatedSlope l r s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand) :
    Tendsto (fun n => regularMatterPhase (periodicSymbol n)
      (periodicRoot l r s n)) atTop (𝓝 (regularMatterPhase 0 s)) := by
  have hroot := periodic_root_tendsto hs
  have hk := periodic_symbol_tendsto_zero
  have hks : Tendsto (fun n => periodicSymbol n * periodicRoot l r s n)
      atTop (𝓝 0) := by simpa using hk.mul hroot
  have hregcont : Continuous (regulatorGap seed) := by
    unfold regulatorGap
    fun_prop
  have hphasecont : Continuous (phaseBlock seed) := by
    unfold phaseBlock matterGap regulatorGap
    fun_prop
  have hreg := hregcont.continuousAt.tendsto.comp hroot
  have hden := hphasecont.continuousAt.tendsto.comp hroot
  have hnum : Tendsto (fun n => periodicRoot l r s n *
      (timeFactor - periodicSymbol n * periodicRoot l r s n) *
      regulatorGap seed (periodicRoot l r s n)) atTop
      (𝓝 (s * timeFactor * regulatorGap seed s)) := by
    simpa using ((hroot.mul (tendsto_const_nhds.sub hks)).mul hreg)
  have hdiv := hnum.div hden (limiting_phase_block_nonzero hs hb)
  have hlim : regularMatterPhase 0 s =
      s * timeFactor * regulatorGap seed s / phaseBlock seed s := by
    simp [regularMatterPhase]
  rw [hlim]
  apply hdiv.congr'
  filter_upwards [] with n
  simp [regularMatterPhase, Function.comp_def]

/-- In the regularized chart, the matter angular component of an exact
finite-pitch eigenvector approaches a finite phase amplitude. -/
theorem scaled_matter_angular_limit {l r s : ℝ} (hs : IsolatedSlope l r s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand)
    (hband : ∀ x ∈ Ioo l r, x ∈ slowBand ∨ x ∈ fastBand) :
    Tendsto (fun n => (scaledEigen (periodicSymbol n)
      (periodicRoot l r s n)).matterAngular) atTop
      (𝓝 (((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ))) := by
  have hreal := regular_matter_phase_limit hs hb
  have hcast : Tendsto (fun n => (regularMatterPhase (periodicSymbol n)
      (periodicRoot l r s n) : ℂ)) atTop (𝓝 (regularMatterPhase 0 s : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hmul : Tendsto (fun n => ((carrier seed).im : ℂ) *
      (regularMatterPhase (periodicSymbol n) (periodicRoot l r s n) : ℂ))
      atTop (𝓝 (((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ))) := by
    simpa using (tendsto_const_nhds (x := ((carrier seed).im : ℂ))).mul hcast
  have hden : Tendsto (fun n => phaseBlock seed (periodicRoot l r s n))
      atTop (𝓝 (phaseBlock seed s)) := by
    have hc : Continuous (phaseBlock seed) := by
      unfold phaseBlock matterGap regulatorGap
      fun_prop
    exact hc.continuousAt.tendsto.comp (periodic_root_tendsto hs)
  apply hmul.congr'
  filter_upwards [periodic_root_exact hs, periodic_small_symbol,
    hden.eventually_ne (limiting_phase_block_nonzero hs hb)] with n hn hk hp
  rw [scaled_matter_angular_identity hk (hband _ hn.1) hp]
  unfold regularMatterPhase
  push_cast
  ring

theorem limiting_matter_angular_nonzero {l r s : ℝ} (hs : IsolatedSlope l r s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand) :
    ((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ) ≠ 0 := by
  have hcarrier : (carrier seed).im ≠ 0 := by
    intro hz
    have hsq := carrier_im_sq seed_background
    rw [hz] at hsq
    nlinarith [seed_carrier_sine_positive]
  have hreg := regulator_gap_nonzero hb
  have hphase := limiting_phase_block_nonzero hs hb
  have hspos := (bands_positive hb).1
  have htime : timeFactor ≠ 0 := by norm_num [timeFactor, timeStep]
  have hr : regularMatterPhase 0 s ≠ 0 := by
    unfold regularMatterPhase
    simp only [zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hspos.ne' htime) hreg) hphase
  exact mul_ne_zero (by exact_mod_cast hcarrier) (by exact_mod_cast hr)

theorem scaled_matter_radial_limit {l r s : ℝ} (hs : IsolatedSlope l r s) :
    Tendsto (fun n => (scaledEigen (periodicSymbol n)
      (periodicRoot l r s n)).matterRadial) atTop (𝓝 0) := by
  simpa [scaledEigen, eigenComponents] using odd_factor_tendsto_zero hs

theorem scaled_chi_radial_limit {l r s : ℝ} (hs : IsolatedSlope l r s) :
    Tendsto (fun n => (scaledEigen (periodicSymbol n)
      (periodicRoot l r s n)).chiRadial) atTop (𝓝 0) := by
  have hroot := periodic_root_tendsto hs
  have hk := periodic_symbol_tendsto_zero
  have hregcont : Continuous (regulatorGap seed) := by
    unfold regulatorGap
    fun_prop
  have hreg := hregcont.continuousAt.tendsto.comp hroot
  have hprod : Tendsto (fun n => periodicSymbol n *
      regulatorGap seed (periodicRoot l r s n)) atTop (𝓝 0) := by
    simpa using hk.mul hreg
  have hdiag : Tendsto (fun n => radialDiagonal seed (periodicSymbol n)
      (-periodicSymbol n * periodicRoot l r s n)) atTop (𝓝 (chiRadial seed)) := by
    have h := (tendsto_const_nhds (x := chiRadial seed)).add hprod
    have h' : Tendsto (fun n => chiRadial seed + periodicSymbol n *
        regulatorGap seed (periodicRoot l r s n)) atTop (𝓝 (chiRadial seed)) := by
      simpa only [add_zero] using h
    apply h'.congr'
    filter_upwards [] with n
    exact (radial_diagonal_restore seed (periodicSymbol n)
      (periodicRoot l r s n)).symm
  have hmixcont : Continuous (realMix seed) := by
    unfold realMix
    fun_prop
  have hmix := hmixcont.continuousAt.tendsto.comp hk
  have hchi : chiRadial seed ≠ 0 :=
    (lt_trans (by norm_num : (0 : ℝ)<1) seed_chi_radial_bound).ne'
  have hratio := hmix.div hdiag hchi
  have hratioC : Tendsto (fun n =>
      (realMix seed (periodicSymbol n) /
        radialDiagonal seed (periodicSymbol n)
          (-periodicSymbol n * periodicRoot l r s n) : ℂ))
      atTop (𝓝 ((realMix seed 0 / chiRadial seed : ℝ) : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hratio
    apply h.congr'
    filter_upwards [] with n
    simp [Function.comp_def]
  have hf := odd_factor_tendsto_zero hs
  have hfinal := hf.mul hratioC
  have hzero : (0 : ℂ) * ((realMix seed 0 / chiRadial seed : ℝ) : ℂ) = 0 := zero_mul _
  rw [hzero] at hfinal
  have hneg : Tendsto (fun n => -(oddFactor (periodicSymbol n)
      (periodicRoot l r s n) *
        (realMix seed (periodicSymbol n) /
          radialDiagonal seed (periodicSymbol n)
            (-periodicSymbol n * periodicRoot l r s n) : ℂ))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hfinal.neg
  apply hneg.congr'
  filter_upwards [] with n
  simp [scaledEigen, eigenComponents, div_eq_mul_inv]

/-- The modal equations are linear in the perturbation amplitudes. Scaling
the published eigenvector cannot turn it into an externally imposed mode. -/
theorem modal_rows_scale {b k d : ℝ} {f : ℂ} {u : Components ℂ}
    (hu : ModalRows b k d f u) (z : ℂ) :
    ModalRows b k d f
      ⟨z * u.matterRadial, z * u.matterAngular, z * u.chiRadial, z * u.chiAngular⟩ := by
  unfold ModalRows at hu ⊢
  dsimp at hu ⊢
  rcases hu with ⟨ha, hs, hc, he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination z * ha
  · linear_combination z * hs
  · linear_combination z * hc
  · linear_combination z * he

/-- At every certified finite-pitch acoustic root, the rescaled vector is
still an eigenvector of the exact V3.7 live two-field first variation. -/
theorem scaled_eigen_modal_rows {k s : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand) (he : acoustic seed k s = 0) :
    ModalRows seed k (-k * s) (oddFactor k s) (scaledEigen k s) := by
  obtain ⟨hr, hp, hh⟩ := mode_nonsingular hk hs he
  have hd : determinant seed k (-k * s) = 0 := by
    rw [acoustic_native, he, mul_zero]
  have hmode := modal_rows_of_det seed_background (tone_laws hk hs).1 hd hr hp hh
  simpa [scaledEigen, oddFactor] using modal_rows_scale hmode (oddFactor k s)

/-- The χ angular part follows from the exact mixed phase row. -/
def chiPhaseRatio (s : ℝ) : ℝ :=
  -(matterAmplitude seed * chiAmplitude seed * gamma) / regulatorGap seed s

theorem scaled_chi_angular_identity {k s : ℝ} (hk : 0 < k)
    (hr : regulatorGap seed s ≠ 0) :
    (scaledEigen k s).chiAngular =
      (chiPhaseRatio s : ℂ) * (scaledEigen k s).matterAngular := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr0 : (regulatorGap seed s : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [scaledEigen, eigenComponents, phase_diagonal_restore]
  unfold chiPhaseRatio phaseMix
  push_cast
  field_simp [hk0, hr0]

theorem chi_phase_ratio_limit {l r s : ℝ} (hs : IsolatedSlope l r s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand) :
    Tendsto (fun n => chiPhaseRatio (periodicRoot l r s n))
      atTop (𝓝 (chiPhaseRatio s)) := by
  have hc : Continuous (regulatorGap seed) := by
    unfold regulatorGap
    fun_prop
  have hreg := hc.continuousAt.tendsto.comp (periodic_root_tendsto hs)
  have hnum : Tendsto (fun _ : ℕ =>
      -(matterAmplitude seed * chiAmplitude seed * gamma)) atTop
      (𝓝 (-(matterAmplitude seed * chiAmplitude seed * gamma))) := tendsto_const_nhds
  have hdiv := hnum.div hreg (regulator_gap_nonzero hb)
  have he : chiPhaseRatio s =
      -(matterAmplitude seed * chiAmplitude seed * gamma) / regulatorGap seed s := rfl
  rw [he]
  apply hdiv.congr'
  filter_upwards [] with n
  simp [chiPhaseRatio, Function.comp_def]

/-- The entire regularized complex eigenvector has a finite phase-only
limit; the χ angle is determined by the same live mixed phase equation. -/
theorem scaled_chi_angular_limit {l r s : ℝ} (hs : IsolatedSlope l r s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand)
    (hband : ∀ x ∈ Ioo l r, x ∈ slowBand ∨ x ∈ fastBand) :
    Tendsto (fun n => (scaledEigen (periodicSymbol n)
      (periodicRoot l r s n)).chiAngular) atTop
      (𝓝 ((chiPhaseRatio s : ℂ) *
        (((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ)))) := by
  have hratio := chi_phase_ratio_limit hs hb
  have hratioC : Tendsto (fun n => (chiPhaseRatio (periodicRoot l r s n) : ℂ))
      atTop (𝓝 (chiPhaseRatio s : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hratio
  have hphase := scaled_matter_angular_limit hs hb hband
  have h := hratioC.mul hphase
  apply h.congr'
  filter_upwards [periodic_root_exact hs] with n hn
  exact (scaled_chi_angular_identity (periodic_symbol_positive n)
    (regulator_gap_nonzero (hband _ hn.1))).symm

end
end C19Goldstone
