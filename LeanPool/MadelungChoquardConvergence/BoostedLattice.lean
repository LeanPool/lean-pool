/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedPhase
public import LeanPool.SchrodingerPoissonConvergence.PhaseFrame
public import LeanPool.SchrodingerPoissonConvergence.Consistency

/-! # Joint native defects for a sampled moving Choquard profile -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- Macroscopic time of a centered lattice layer. -/
def slowSampleTime (h mesh : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (h * mesh ^ 2)

/-- Samples of the boosted matter envelope on the comparison mesh. -/
def movingMatterSamples (A : MacroPoint → ℝ) (freq k h mesh : ℝ)
    (n : ℕ) : Profile CubicSite :=
  fun i => boostedMatter A freq k (slowSampleTime h mesh n) (samplePoint mesh i)

/-- Samples of the translated regulator envelope on the comparison mesh. -/
def movingPotentialSamples (V : MacroPoint → ℝ) (k h mesh : ℝ)
    (n : ℕ) (i : CubicSite) : ℝ :=
  boostedPotential V k (slowSampleTime h mesh n) (samplePoint mesh i)

/-- Native comparison history with the exact centered carrier restored. -/
def movingChoquardSamples (A V : MacroPoint → ℝ) (freq k h mesh : ℝ)
    (z : ℂ) : History := fun n =>
  (phaseScale (z ^ n) (matter (mesh ^ 2) (movingMatterSamples A freq k h mesh n)),
    regulator (mesh ^ 2) (movingPotentialSamples V k h mesh n))

/-- The actual native two-channel defects coincide with the demodulated
ones, with the same middle layer used in both forces. -/
theorem moving_samples_native_defects (A V : MacroPoint → ℝ) (freq k h mesh : ℝ)
    {z : ℂ} (hu : ‖z‖ = 1) (n : ℕ) (i : CubicSite) :
    let p := movingMatterSamples A freq k h mesh
    let v := movingPotentialSamples V k h mesh
    let ref := movingChoquardSamples A V freq k h mesh z
    matterStepDefect h ref n i = z ^ (n + 1) *
      psiDefect infiniteC19 h (mesh ^ 2) z (p n) (p (n + 1)) (p (n + 2)) (v (n + 1)) i ∧
    regulatorStepDefect h ref n i =
      chiDefect infiniteC19 h (mesh ^ 2) (p (n + 1)) (v n) (v (n + 1)) (v (n + 2)) i := by
  intro p v ref
  have hz : normSq (z ^ (n + 1)) = 1 := by
    rw [normSq_eq_norm_sq, norm_pow, hu, one_pow, one_pow]
  have hinv : z * star z = 1 := by
    rw [Complex.star_def, mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one]
  have hold : z ^ n = z ^ (n + 1) * star z := by
    rw [pow_succ, mul_assoc, hinv, mul_one]
  have hreg : (ref (n + 1)).2 = regulator (mesh ^ 2) (v (n + 1)) := rfl
  have hnew : z ^ (n + 2) = z ^ (n + 1) * z := pow_succ z (n + 1)
  constructor
  · unfold matterStepDefect psiDefect centerDifference scalarCenteredStep
    change z ^ (n + 2) * matter _ (p (n + 2)) i - 2 * (z ^ (n + 1) * matter _ (p (n + 1)) i) +
        z ^ n * matter _ (p n) i - (h : ℂ) ^ 2 * psiForce _ (phaseScale (z ^ (n + 1)) (matter _ (p
          (n + 1))))
          _ i = _
    rw [hreg, psi_phase_covariant _ _ _ _ hz]
    conv_lhs => rw [hnew]
    have hOldTerm := congrArg (fun w : ℂ => w * matter (mesh ^ 2) (p n) i) hold
    change z ^ n * matter (mesh ^ 2) (p n) i =
      (z ^ (n + 1) * star z) * matter (mesh ^ 2) (p n) i at hOldTerm
    rw [hOldTerm]
    simp only [matter]
    ring
  · unfold regulatorStepDefect chiDefect centerDifference scalarCenteredStep
    change regulator _ (v (n + 2)) i - 2 * regulator _ (v (n + 1)) i + regulator _ (v n) i -
      (h : ℂ) ^ 2 * chiForce _ (phaseScale (z ^ (n + 1)) (matter _ (p (n + 1)))) _ i = _
    rw [hreg, chi_phase_invariant _ _ _ _ hz]
    ring

/-- The joint bound uses the actual sampled time quotients and spatial
stencils. The leading coupled force terms cancel on the same profile. -/
theorem moving_samples_joint_defects {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k h mesh : ℝ)
    (hh : h ≠ 0) (hm : mesh ≠ 0) (stable : 0 ≤ centeredPhaseRateSq h 361)
    (n : ℕ) (i : CubicSite) :
    let p := movingMatterSamples A freq k h mesh
    let v := movingPotentialSamples V k h mesh
    let ref := movingChoquardSamples A V freq k h mesh (carrierStep h)
    let e := mesh ^ 2
    let s := (h : ℂ) * (e : ℝ)
    let x := samplePoint mesh i
    let τ := slowSampleTime h mesh (n + 1)
    let B := boostedTimeRate A freq k τ x
    let Em := (p n i - p (n + 1) i + s * B) / s ^ 2
    let Ep := (p (n + 2) i - p (n + 1) i - s * B) / s ^ 2
    let Cv := ((v (n + 2) i : ℂ) - 2 * v (n + 1) i + v n i) / s ^ 2
    let K := scaledStencil infiniteC19 e (p (n + 1)) i
    let P := scaledStencil infiniteC19 e (fun j => (v (n + 1) j : ℂ) * p (n + 1) j) i
    let U := scaledStencil infiniteC19 e (fun j => (v (n + 1) j : ℂ)) i
    ‖matterStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 *
      (2 * |carrierFrequency h - 19| * ‖B‖ + ‖K - 12 * boostedLap A freq k τ x‖ +
        e * (‖Ep‖ + ‖Em‖ + ‖psiTail e (v (n + 1) i) (p (n + 1) i) K P‖)) ∧
    ‖regulatorStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 *
      (‖U - 12 * (continuumLap (boostedPotential V k τ) x : ℂ)‖ +
        e * (‖Cv‖ + ‖chiTail e (v (n + 1) i) (p (n + 1) i) K P‖)) := by
  intro p v ref e s x τ B Em Ep Cv K P U
  have hne : e ≠ 0 := pow_ne_zero 2 hm
  have hs : s ≠ 0 := mul_ne_zero (by exact_mod_cast hh) (by exact_mod_cast hne)
  have hpow : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hprev : p n i = p (n + 1) i - s * B + s ^ 2 * Em := by
    dsimp only [Em]
    field_simp
    ring
  have hnext : p (n + 2) i = p (n + 1) i + s * B + s ^ 2 * Ep := by
    dsimp only [Ep]
    field_simp
    ring
  have ht : (v (n + 2) i : ℂ) - 2 * v (n + 1) i + v n i = s ^ 2 * Cv := by
    dsimp only [Cv]
    field_simp
  have hp := carrier_exact h stable
  obtain ⟨hdp, hdv⟩ := moving_samples_native_defects A V freq k h mesh hp.unit n i
  change matterStepDefect h ref n i = _ at hdp
  change regulatorStepDefect h ref n i = _ at hdv
  rw [hdp, hdv, norm_mul, norm_pow, hp.unit, one_pow, one_mul]
  obtain ⟨hSch, hPoi⟩ := boosted_continuum_pair profile k τ x
  exact ⟨norm_psi_defect _ (sq_nonneg mesh) hp _ _ _ _ i B Em Ep K P _
      hprev hnext (stencil_eq_scaled _ hne _ _) (stencil_eq_scaled _ hne _ _) hSch,
    norm_chi_defect _ (sq_nonneg mesh) _ _ _ _ i Cv K P U _
      ht (stencil_eq_scaled _ hne _ _) (stencil_eq_scaled _ hne _ _) (stencil_eq_scaled _ hne _ _)
        hPoi⟩

end
end C19Madelung
