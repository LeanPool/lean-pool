/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.ModeLimit

/-! # Classical symmetry-to-gapless-mode certificate on one occupied orbit -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining LeanDirac Filter Set
open scoped Topology
noncomputable section

/-- The real mode used by the native history has a nonzero physical phase
amplitude at launch; the complex regularization has not hidden a vanishing
real perturbation. -/
theorem real_phase_launch_limit {lo hi s : ℝ} (hs : IsolatedSlope lo hi s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand)
    (hband : ∀ x ∈ Ioo lo hi, x ∈ slowBand ∨ x ∈ fastBand) :
    Tendsto (fun n => (realHistory
      (tone (periodicSymbol n) (periodicRoot lo hi s n))
      (scaledEigen (periodicSymbol n) (periodicRoot lo hi s n)) 0).matterAngular)
      atTop (𝓝 ((carrier seed).im * regularMatterPhase 0 s)) := by
  have h := scaled_matter_angular_limit hs hb hband
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  have hre' : Tendsto (Complex.re ∘ fun n => (scaledEigen (periodicSymbol n)
      (periodicRoot lo hi s n)).matterAngular) atTop
      (𝓝 ((carrier seed).im * regularMatterPhase 0 s)) := by
    simpa using hre
  apply hre'.congr'
  filter_upwards [] with n
  simp [realHistory]

theorem real_phase_launch_nonzero {lo hi s : ℝ} (hs : IsolatedSlope lo hi s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand) :
    (carrier seed).im * regularMatterPhase 0 s ≠ 0 := by
  intro hz
  have hzC : ((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ) = 0 := by
    exact_mod_cast hz
  exact limiting_matter_angular_nonzero hs hb hzC

/-- The regularized phase-directed eigenvector is itself the derivative of
unmodified nonlinear V3.7 trajectories at every finite elapsed step, for
every launch strength. This closes the potential modal-to-history gap. -/
theorem scaled_mode_exact_history {Site : Type} [Fintype Site]
    (g : C19Lattice Site) (φ : Site → ℝ) {k s : ℝ}
    (hm : SpatialMode g k φ) (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand)
    (he : acoustic seed k s = 0) :
    let u := realHistory (tone k s) (scaledEigen k s)
    (∀ n, RippleRows seed k u n) ∧
    (∀ n, HistoryDerivative φ (u n)
      (fun x => nativeModeHistory g seed φ u x n)) ∧
    (∀ x n,
      let a := nativeModeHistory g seed φ u x
      let q := fun j => carrierLayer (carrier seed ^ j) (layer (a j).1 (a j).2)
      LeanGauge.advance timeStep (c19Bond g) (q n) (q (n + 1)) = q (n + 2)) := by
  dsimp only
  let u := realHistory (tone k s) (scaledEigen k s)
  have hu (n : ℕ) : RippleRows seed k u n :=
    ripple_rows_of_modes (tone_laws hk hs).1 (scaled_eigen_modal_rows hk hs he) n
  exact ⟨hu, exact_history_derivative seed_background hm u hu,
    fun x n => perturbed_history_exact g seed_background φ u x n⟩

/-- The conclusion is in the rotating matter chart. `frequency` is measured
from the exact centered-step multiplier; the two radial entries of a
regularized native eigenvector vanish, while its matter angular entry has a
nonzero limit. The finite-pitch mode and live density history share the
same acoustic root on the same occupied background. -/
structure PhaseBranch (lo hi s : ℝ) : Prop where
  isolated : IsolatedSlope lo hi s
  frequency : Tendsto (fun n => measuredFrequency (periodicSymbol n)
    (periodicRoot lo hi s n)) atTop (𝓝 0)
  matterRadial : Tendsto (fun n => (scaledEigen (periodicSymbol n)
    (periodicRoot lo hi s n)).matterRadial) atTop (𝓝 0)
  chiRadial : Tendsto (fun n => (scaledEigen (periodicSymbol n)
    (periodicRoot lo hi s n)).chiRadial) atTop (𝓝 0)
  matterAngular : Tendsto (fun n => (scaledEigen (periodicSymbol n)
    (periodicRoot lo hi s n)).matterAngular) atTop
    (𝓝 (((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ)))
  chiAngular : Tendsto (fun n => (scaledEigen (periodicSymbol n)
    (periodicRoot lo hi s n)).chiAngular) atTop
    (𝓝 ((chiPhaseRatio s : ℂ) *
      (((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ))))
  angularNonzero : ((carrier seed).im : ℂ) * (regularMatterPhase 0 s : ℂ) ≠ 0
  physicalAngular : Tendsto (fun n => (realHistory
    (tone (periodicSymbol n) (periodicRoot lo hi s n))
    (scaledEigen (periodicSymbol n) (periodicRoot lo hi s n)) 0).matterAngular)
    atTop (𝓝 ((carrier seed).im * regularMatterPhase 0 s))
  physicalNonzero : (carrier seed).im * regularMatterPhase 0 s ≠ 0
  live : ∀ᶠ n in atTop, ∃ u : ℕ → Components ℝ,
    LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0 seed
      (periodicSymbol n) (periodicRoot lo hi s n) u ∧
    ModalRows seed (periodicSymbol n)
      (-periodicSymbol n * periodicRoot lo hi s n)
      (oddFactor (periodicSymbol n) (periodicRoot lo hi s n))
      (scaledEigen (periodicSymbol n) (periodicRoot lo hi s n))
  scaledLive : ∀ᶠ n in atTop,
    let g := periodicC19Geometry (n + 3)
    let φ := axisRipple (n + 3) 1
    let u := realHistory (tone (periodicSymbol n) (periodicRoot lo hi s n))
      (scaledEigen (periodicSymbol n) (periodicRoot lo hi s n))
    ∀ m, HistoryDerivative φ (u m)
      (fun x => nativeModeHistory g seed φ u x m)

theorem phase_branch_of_isolated {lo hi s : ℝ} (hs : IsolatedSlope lo hi s)
    (hb : s ∈ slowBand ∨ s ∈ fastBand)
    (hband : ∀ x ∈ Ioo lo hi, x ∈ slowBand ∨ x ∈ fastBand)
    (hl : 0 < lo) : PhaseBranch lo hi s := by
  refine ⟨hs, frequency_tendsto_zero hs hl,
    scaled_matter_radial_limit hs, scaled_chi_radial_limit hs,
    scaled_matter_angular_limit hs hb hband,
    scaled_chi_angular_limit hs hb hband,
    limiting_matter_angular_nonzero hs hb,
    real_phase_launch_limit hs hb hband,
    real_phase_launch_nonzero hs hb, ?_, ?_⟩
  · filter_upwards [periodic_root_exact hs, periodic_small_symbol] with n hn hk
    obtain ⟨u, hu⟩ := exact_sound (periodic_spatial_mode n)
      (axis_ripple_origin (n + 3) 1) hk (hband _ hn.1) hn.2
    exact ⟨u, hu, scaled_eigen_modal_rows hk (hband _ hn.1) hn.2⟩
  · filter_upwards [periodic_root_exact hs, periodic_small_symbol] with n hn hk
    exact (scaled_mode_exact_history (periodicC19Geometry (n + 3))
      (axisRipple (n + 3) 1) (periodic_spatial_mode n) hk
      (hband _ hn.1) hn.2).2.1

/-- Two distinct exact live branches of the same occupied action have the
classical symmetry-to-gapless-mode certificate. No quantum particle or
symmetry-breaking thermodynamic limit is claimed. -/
theorem two_classical_phase_branches :
    ∃ slow fast : ℝ,
      PhaseBranch (64 / 1000) (65 / 1000) slow ∧
      PhaseBranch (2486 / 1000) (2487 / 1000) fast := by
  obtain ⟨slow, hs⟩ := slow_slope_exists
  obtain ⟨fast, hf⟩ := fast_slope_exists
  refine ⟨slow, fast, ?_, ?_⟩
  · exact phase_branch_of_isolated hs (Or.inl hs.interior)
      (fun x hx => Or.inl hx) (by norm_num)
  · exact phase_branch_of_isolated hf (Or.inr hf.interior)
      (fun x hx => Or.inr hx) (by norm_num)

end
end C19Goldstone
