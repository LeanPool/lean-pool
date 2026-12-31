/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedConsistency
public import LeanPool.MadelungChoquardConvergence.BoostedWeightedTime

/-! # Joint residual with Taylor caps selected from the same profile -/

@[expose] public section

namespace C19Madelung

open Complex Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

private theorem ray_weight_den (x : MacroPoint) : 1 ≤ 1 + macroTaxicab x := by
  unfold macroTaxicab
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
    (fun j _ => abs_nonneg (x j))
  linarith

private theorem ray_weight_bound (x : MacroPoint) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    c / (1 + macroTaxicab x) ^ j ≤ c :=
  div_le_self hc (one_le_pow₀ (ray_weight_den x))

/-- Uniform fourth directional derivative bound for the boosted matter. -/
def movingMatterRayCap (C k : ℝ) : ℝ :=
  (∑ d : C19Neighbor, phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) 4) * (20 * C)

/-- Uniform in site and midpoint, the derivative constants are obtained
from the same standing certificate and the declared boost. The exact
higher-order native force terms remain visible. -/
theorem moving_samples_residual_with_profile_caps {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k : ℝ) {h mesh : ℝ}
    (hh : 0 < h) (hm : 0 < mesh) (hm₁ : mesh ≤ 1)
    (stable : 0 ≤ centeredPhaseRateSq h 361) (n : ℕ) (i : CubicSite) :
    let p := movingMatterSamples A freq k h mesh (n + 1)
    let v := movingPotentialSamples V k h mesh (n + 1)
    let ref := movingChoquardSamples A V freq k h mesh (carrierStep h)
    let e := mesh ^ 2
    let B := boostedTimeRate A freq k (slowSampleTime h mesh (n + 1)) (samplePoint mesh i)
    let K := scaledStencil infiniteC19 e p i
    let P := scaledStencil infiniteC19 e (fun j => (v j : ℂ) * p j) i
    let a := 2 * kinetic * k
    let Tψ := phaseDerivativeCap (-boostFrequency freq k) 2 * ((max 1 |a|) ^ 2 * (20 * C))
    let Tχ := a ^ 2 * (12 * C)
    ‖matterStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 *
      ((6859 / 2 : ℝ) * h ^ 2 * ‖B‖ +
        e * (4 * movingMatterRayCap C k + 2 * Tψ + ‖psiTail e (v i) (p i) K P‖)) ∧
    ‖regulatorStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 *
      (e * (2 * C + 2 * Tχ + ‖chiTail e (v i) (p i) K P‖)) := by
  intro p v ref e B K P a Tψ Tχ
  have hC : 0 ≤ C := by
    have h := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans h
  let x := samplePoint mesh i
  let τ := slowSampleTime h mesh (n + 1)
  apply moving_sample_pointwise_consistency profile k hh hm stable n i
  · intro d s _
    let q := k * (c19Coord 0 d : ℝ)
    let y := x - τ • boostVelocity k + s • offsetVector d
    have hq := phaseDerivativeCap_nonneg q 4
    have hd : phaseDerivativeCap q 4 ≤ ∑ d : C19Neighbor, phaseDerivativeCap (k * (c19Coord 0 d :
      ℝ))
      4 :=
      Finset.single_le_sum (fun d _ => phaseDerivativeCap_nonneg (k * (c19Coord 0 d : ℝ)) 4)
        (Finset.mem_univ d)
    exact (boosted_matter_ray_weight profile k τ x d s 4 le_rfl).trans
      ((mul_le_mul_of_nonneg_left (ray_weight_bound y (by positivity : 0 ≤ 20 * C) 2) hq).trans
        (mul_le_mul_of_nonneg_right hd (by positivity)))
  · intro d s hs
    have hline : spatialLine (boostedPotential V k τ) x d =
        spatialLine V (x - τ • boostVelocity k) d := by
      funext r
      unfold boostedPotential translatedProfile spatialLine
      abel_nf
    change |iteratedDeriv 4 (spatialLine (boostedPotential V k τ) x d) s| ≤ C
    rw [hline]
    have ha : |s| ≤ 1 := (abs_le.mpr hs).trans hm₁
    exact (profile.fourthRegulator (x - τ • boostVelocity k) d s ha).trans
      (ray_weight_bound (x - τ • boostVelocity k) hC 3)
  · intro r _
    obtain ⟨hp, _⟩ := boosted_time_second_weights profile k r x
    exact hp.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ray_weight_bound (x - r • boostVelocity k) (by positivity : 0 ≤
        20 * C) 2)
        (sq_nonneg _)) (phaseDerivativeCap_nonneg _ _))
  · intro r _
    obtain ⟨_, hc⟩ := boosted_time_second_weights profile k r x
    exact hc.trans (mul_le_mul_of_nonneg_left
      (ray_weight_bound (x - r • boostVelocity k) (by positivity : 0 ≤ 12 * C) 2) (sq_nonneg _))

end
end C19Madelung
