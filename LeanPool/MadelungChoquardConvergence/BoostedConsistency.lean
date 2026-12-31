/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedSpatial
public import LeanPool.MadelungChoquardConvergence.BoostedTime

/-! # Pointwise consistency of the exact moving reference history -/

@[expose] public section

namespace C19Madelung

open Complex Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

theorem slowSampleTime_next (h mesh : ℝ) (n : ℕ) :
    slowSampleTime h mesh (n + 1) = slowSampleTime h mesh n + h * mesh ^ 2 := by
  unfold slowSampleTime
  push_cast
  ring

/-- The carrier and the phase common to every site cancel from the
same-layer bond pairing. The surviving phase is the resolved boost
wave number times the actual C19 displacement. -/
theorem moving_sample_bond_phase (A : MacroPoint → ℝ) (freq k h mesh : ℝ)
    (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    let τ := slowSampleTime h mesh n
    let x := samplePoint mesh i
    let y := samplePoint mesh (infiniteC19.neighbor i d)
    let p := movingMatterSamples A freq k h mesh n
    star (p i) * p (infiniteC19.neighbor i d) =
      (A (x - τ • boostVelocity k) : ℂ) * A (y - τ • boostVelocity k) *
        unitPhase (k * mesh * (c19Coord 0 d : ℝ)) := by
  intro τ x y p
  have hy : y 0 = x 0 + mesh * (c19Coord 0 d : ℝ) := by
    change mesh * ((i 0 + c19Coord 0 d : ℤ) : ℝ) = mesh * (i 0 : ℝ) + _
    push_cast
    ring
  have hθ : boostAngle freq k τ y =
      boostAngle freq k τ x + k * mesh * (c19Coord 0 d : ℝ) := by
    unfold boostAngle
    rw [hy]
    ring
  have hphase (a b : ℝ) : unitPhase (a + b) = unitPhase a * unitPhase b := by
    unfold unitPhase
    push_cast
    rw [add_mul, Complex.exp_add]
  have hu (θ : ℝ) : star (unitPhase θ) * unitPhase θ = 1 := by
    rw [mul_comm, Complex.star_def, mul_conj, normSq_eq_norm_sq, unitPhase_norm, one_pow,
      ofReal_one]
  change star (boostedMatter A freq k τ x) * boostedMatter A freq k τ y = _
  unfold boostedMatter
  rw [hθ, hphase, star_mul, show star ((A (x - τ • boostVelocity k) : ℝ) : ℂ) =
    (A (x - τ • boostVelocity k) : ℝ) by simp]
  linear_combination
    ((A (x - τ • boostVelocity k) : ℂ) * A (y - τ • boostVelocity k)*
      unitPhase (k * mesh * (c19Coord 0 d : ℝ))) * hu (boostAngle freq k τ x)

/-- The physical lattice samples have the same bond phase after the
known weak-amplitude factor, for every unit native carrier. -/
theorem moving_native_sample_bond_phase (A V : MacroPoint → ℝ) (freq k h mesh : ℝ)
    {z : ℂ} (hu : ‖z‖ = 1) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    let τ := slowSampleTime h mesh n
    let x := samplePoint mesh i
    let y := samplePoint mesh (infiniteC19.neighbor i d)
    let p := (movingChoquardSamples A V freq k h mesh z n).1
    star (p i) * p (infiniteC19.neighbor i d) =
      (mesh ^ 4 : ℝ) * (A (x - τ • boostVelocity k) : ℂ) * A (y - τ • boostVelocity k) *
        unitPhase (k * mesh * (c19Coord 0 d : ℝ)) := by
  intro τ x y p
  let q := movingMatterSamples A freq k h mesh n
  have hz : star (z ^ n) * z ^ n = 1 := by
    rw [mul_comm, Complex.star_def, mul_conj, normSq_eq_norm_sq, norm_pow, hu, one_pow, one_pow,
      ofReal_one]
  have he (j : CubicSite) : p j = z ^ n * ((mesh ^ 2 : ℝ) * q j) := rfl
  rw [he, he]
  have hre : star ((mesh ^ 2 : ℝ) : ℂ) = (mesh ^ 2 : ℝ) := by simp
  simp only [star_mul, hre]
  have hs := moving_sample_bond_phase A freq k h mesh n i d
  change star (q i) * q (infiniteC19.neighbor i d) = _ at hs
  calc
    _ = (mesh ^ 4 : ℝ) * (star (q i) * q (infiniteC19.neighbor i d)) := by
      push_cast
      linear_combination ((mesh : ℂ) ^ 4 * star (q i) * q (infiniteC19.neighbor i d)) * hz
    _ = _ := by rw [hs]; ring


/-- Sitewise joint residual estimate with explicit spatial Taylor and
temporal derivative caps, and with every native nonlinear force tail retained. -/
theorem moving_sample_pointwise_consistency {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k : ℝ) {h mesh : ℝ}
    (hh : 0 < h) (hm : 0 < mesh) (stable : 0 ≤ centeredPhaseRateSq h 361)
    (n : ℕ) (i : CubicSite) {Sψ Sχ Tψ Tχ : ℝ}
    (spatialψ : ∀ d r, r ∈ Icc (-mesh) mesh →
      ‖iteratedDeriv 4 (macroRay (boostedMatter A freq k (slowSampleTime h mesh (n + 1)))
        (samplePoint mesh i) d) r‖ ≤ Sψ)
    (spatialχ : ∀ d r, r ∈ Icc (-mesh) mesh →
      |iteratedDeriv 4 (spatialLine (boostedPotential V k (slowSampleTime h mesh (n + 1)))
        (samplePoint mesh i) d) r| ≤ Sχ)
    (timeψ : ∀ r ∈ Icc (slowSampleTime h mesh (n + 1) - h * mesh ^ 2)
        (slowSampleTime h mesh (n + 1) + h * mesh ^ 2),
      ‖iteratedDeriv 2 (fun t => boostedMatter A freq k t (samplePoint mesh i)) r‖ ≤ Tψ)
    (timeχ : ∀ r ∈ Icc (slowSampleTime h mesh (n + 1) - h * mesh ^ 2)
        (slowSampleTime h mesh (n + 1) + h * mesh ^ 2),
      ‖iteratedDeriv 2 (fun t => (boostedPotential V k t (samplePoint mesh i) : ℂ)) r‖ ≤ Tχ) :
    let p := movingMatterSamples A freq k h mesh (n + 1)
    let v := movingPotentialSamples V k h mesh (n + 1)
    let ref := movingChoquardSamples A V freq k h mesh (carrierStep h)
    let e := mesh ^ 2
    let B := boostedTimeRate A freq k (slowSampleTime h mesh (n + 1)) (samplePoint mesh i)
    let K := scaledStencil infiniteC19 e p i
    let P := scaledStencil infiniteC19 e (fun j => (v j : ℂ) * p j) i
    ‖matterStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 *
      ((6859 / 2 : ℝ) * h ^ 2 * ‖B‖ + e * (4 * Sψ + 2 * Tψ + ‖psiTail e (v i) (p i) K P‖)) ∧
    ‖regulatorStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 *
      (e * (2 * Sχ + 2 * Tχ + ‖chiTail e (v i) (p i) K P‖)) := by
  intro p v ref e B K P
  let τ := slowSampleTime h mesh (n + 1)
  let x := samplePoint mesh i
  have hs : 0 < h * mesh ^ 2 := by positivity
  have hp : slowSampleTime h mesh n = τ - h * mesh ^ 2 := by
    dsimp only [τ]
    rw [slowSampleTime_next]
    ring
  have hn : slowSampleTime h mesh (n + 2) = τ + h * mesh ^ 2 := slowSampleTime_next h mesh (n + 1)
  obtain ⟨hEm, hEp, hCv⟩ := moving_time_quotients profile k τ (h * mesh ^ 2) x hs timeψ timeχ
  have hSψ := boosted_matter_scaled_stencil profile.matterSmooth freq k τ mesh Sψ hm i spatialψ
  have hV : ContDiff ℝ 4 (boostedPotential V k τ) := by
    unfold boostedPotential translatedProfile
    exact profile.regulatorSmooth.comp (by fun_prop)
  have hSχ := sample_scaled_stencil_of_local_fourth mesh Sχ hm _ hV i spatialχ
  have hcarrier := carrier_frequency_error h stable
  have hμ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcarrier
    (by norm_num : 0 ≤ (2 : ℝ))) (norm_nonneg B)
  obtain ⟨hψ, hχ⟩ := moving_samples_joint_defects profile k h mesh hh.ne' hm.ne' stable n i
  simp only [movingMatterSamples, movingPotentialSamples, hp, hn, ofReal_pow] at hψ hχ
  simp only [ofReal_mul, ofReal_pow] at hEm hEp hCv
  change _ ≤ _ * (2 * |carrierFrequency h - 19| * ‖B‖ + _ +
    e * (_ + _ + ‖psiTail e (v i) (p i) K P‖)) at hψ
  change _ ≤ _ * (_ + e * (_ + ‖chiTail e (v i) (p i) K P‖)) at hχ
  have hfac : 0 ≤ h ^ 2 * e ^ 2 := by positivity
  have he : 0 ≤ e := sq_nonneg _
  constructor
  · refine hψ.trans (mul_le_mul_of_nonneg_left ?_ hfac)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hEp hEm) he
    have hsp : ‖K - 12 * boostedLap A freq k τ x‖ ≤ 4 * Sψ * e := hSψ
    dsimp only [x] at hsp hEm hEp
    linarith only [hμ, hsp, hsum]
  · refine hχ.trans (mul_le_mul_of_nonneg_left ?_ hfac)
    have hc := mul_le_mul_of_nonneg_left hCv he
    have hsp : ‖scaledStencil infiniteC19 (mesh ^ 2) (fun j => (boostedPotential V k (slowSampleTime
      h mesh (n + 1)) (samplePoint mesh j) : ℂ)) i -
        12 * (continuumLap (boostedPotential V k τ) x : ℂ)‖ ≤ 2 * Sχ * e := hSχ
    dsimp only [x, τ, e] at hsp hc ⊢
    linarith only [hsp, hc]

end
end C19Madelung
