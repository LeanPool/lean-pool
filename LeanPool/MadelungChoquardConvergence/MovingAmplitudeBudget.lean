/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedLattice
public import LeanPool.MadelungChoquardConvergence.BoostedWeightTransfer

/-! # Uniform amplitude budgets for the translated comparison -/

@[expose] public section

namespace C19Madelung

open Complex Filter LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
  Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- In a fixed slow-time window, one fixed dilation gives both matter
norms and the pointwise regulator cap on every layer of the actual moving
reference. These are the same thresholds as the standing continuation. -/
theorem moving_sample_amplitude_budgets {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k T : ℝ) (hT : 0 ≤ T) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ {t h : ℝ}, 0 < t → t ≤ 1 → 0 ≤ h →
        ∀ {z : ℂ}, ‖z‖ = 1 → ∀ n : ℕ, slowSampleTime h ((b * t) ^ 2) n ≤ T →
          let ref := movingChoquardSamples A V freq k h ((b * t) ^ 2) z
          SpatialBound 3 (ref n).1 (t ^ 2 / 4864) ∧
          SpatialBound 2 (ref n).1 1 ∧
          SpatialBound 6 (fun i => (ref n).2 i - 19) 1 ∧
          (∀ i, ‖(ref n).1 i‖ ≤ t ^ 4 ∧ ‖(ref n).2 i - 19‖ ≤ t ^ 4 / 1216) ∧
          Tendsto (ref n).1 cofinite (𝓝 0) ∧ Tendsto (ref n).2 cofinite (𝓝 19) := by
  have hC : 0 ≤ C := by
    have h := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans h
  let Q := 1 + T * macroTaxicab (boostVelocity k)
  have hQ := macroTaxicab_nonneg (boostVelocity k)
  have hQ1 : 1 ≤ Q := le_add_of_nonneg_right (mul_nonneg hT hQ)
  let K := C * Q ^ 3
  have hK : 0 ≤ K := by dsimp only [K, Q]; positivity
  obtain ⟨b, hb, hb₁, hbCap⟩ := exists_fixed_dilation_for_sample_norms K hK
  refine ⟨b, hb, hb₁, ?_⟩
  intro t h ht ht₁ hh z hz n htime ref
  let m := (b * t) ^ 2
  let τ := slowSampleTime h m n
  let p := (ref n).1
  let c := (ref n).2
  let u := fun i => c i - 19
  have hm : 0 < m := sq_pos_of_pos (mul_pos hb ht)
  have hτ : |τ| ≤ T := by
    rw [abs_of_nonneg (by unfold τ slowSampleTime; positivity)]
    exact htime
  have hshift (x : MacroPoint) : macroTaxicab (x - (x - τ • boostVelocity k)) ≤ T * macroTaxicab
    (boostVelocity k) := by
    rw [sub_sub_cancel, macroTaxicab_smul]
    exact mul_le_mul_of_nonneg_right hτ hQ
  have hfield (i : CubicSite) :
      ‖p i‖ = m ^ 2*|A (samplePoint m i - τ • boostVelocity k)| ∧
      ‖u i‖ = m ^ 2*|V (samplePoint m i - τ • boostVelocity k)| := by
    constructor
    · change ‖z ^ n * ((m ^ 2 : ℝ) * boostedMatter A freq k τ (samplePoint m i))‖ = _
      simp [norm_pow, hz, boostedMatter, Complex.norm_real, Real.norm_eq_abs]
    · change ‖(regulator (m ^ 2) (fun j => boostedPotential V k τ (samplePoint m j)) i) - 19‖ = _
      rw [show regulator (m ^ 2) (fun j => boostedPotential V k τ (samplePoint m j)) i - 19 =
        ((m ^ 2 * V (samplePoint m i - τ • boostVelocity k) : ℝ) : ℂ) by
          unfold regulator boostedPotential translatedProfile
          push_cast
          ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg m)]
  have hp (i : CubicSite) : ‖p i‖ ≤ K * (b * t) ^ 4 / (1 + m * latticeTaxicab i) ^ 3 := by
    let x := samplePoint m i
    have hs := shifted_radial_weight x (x - τ • boostVelocity k) _ C (hshift x) hC 3
    have h := (profile.matterDecay (x - τ • boostVelocity k)).trans hs
    have heq : 1 + macroTaxicab x = 1 + m * latticeTaxicab i := by
      dsimp only [x]
      rw [macroTaxicab, samplePoint_taxicab _ hm.le]
    rw [heq] at h
    rw [(hfield i).1]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg m)).trans_eq (by dsimp only [m, K, Q]; ring)
  have hu (i : CubicSite) : ‖u i‖ ≤ K * (b * t) ^ 4 / (1 + m * latticeTaxicab i) := by
    let x := samplePoint m i
    have hs := shifted_radial_weight x (x - τ • boostVelocity k) _ C (hshift x) hC 1
    simp only [pow_one] at hs
    have h := (profile.regulatorDecay (x - τ • boostVelocity k)).trans hs
    have heq : 1 + macroTaxicab x = 1 + m * latticeTaxicab i := by
      dsimp only [x]
      rw [macroTaxicab, samplePoint_taxicab _ hm.le]
    rw [heq] at h
    have hcQ : C * Q ≤ K := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ hQ1 (by decide : 1 ≤ 3)) hC
    rw [(hfield i).2]
    refine (mul_le_mul_of_nonneg_left (h.trans (div_le_div_of_nonneg_right hcQ
      (by have := latticeTaxicab_nonneg i; positivity))) (sq_nonneg m)).trans_eq ?_
    dsimp only [m]
    ring
  obtain ⟨hp₃, hp₂, hu₆, hpoint⟩ := hbCap t ht ht₁ p c hp hu
  have hpFar := tendsto_of_radial_sample_decay m (K * (b * t) ^ 4) hm (by positivity)
    3 (by decide) p hp
  have huFar := tendsto_of_radial_sample_decay m (K * (b * t) ^ 4) hm (by positivity)
    1 (by decide) u (by simpa only [pow_one] using hu)
  have hcFar : Tendsto c cofinite (𝓝 19) := by
    simpa only [u, sub_add_cancel, zero_add] using huFar.add_const (19 : ℂ)
  exact ⟨hp₃, hp₂, hu₆, hpoint, hpFar, hcFar⟩

end
end C19Madelung
