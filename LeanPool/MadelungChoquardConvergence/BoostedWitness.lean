/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedLattice

/-! # Nonzero moving Choquard samples -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

theorem boostVelocity_ne_zero {k : ℝ} (hk : k ≠ 0) : boostVelocity k ≠ 0 := by
  intro hv
  apply hk
  simpa [boostVelocity, boostAxis, kinetic] using congrFun hv (0 : Fin 3)

theorem moving_initial_density (A V : MacroPoint → ℝ) (freq k h mesh : ℝ) (z : ℂ) :
    normSq ((movingChoquardSamples A V freq k h mesh z 0).1 0) = mesh ^ 4 * (A 0) ^ 2 := by
  have hsite : samplePoint mesh (0 : CubicSite) = 0 := by
    funext j
    simp [samplePoint]
  simp only [movingChoquardSamples, phaseScale, pow_zero, one_mul, matter, movingMatterSamples]
  rw [normSq_mul, normSq_ofReal, boostedMatter_normSq, hsite]
  simp only [slowSampleTime, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
  ring

/-- The same Choquard witness supplies a nonzero initial lattice sample
and a nonzero moving continuum current for every nonzero boost. -/
theorem exists_nonzero_moving_sample {k mesh : ℝ} (hk : k ≠ 0) (hm : mesh ≠ 0) :
    ∃ A V : MacroPoint → ℝ, ∃ freq C : ℝ,
      StandingWeightedProfile A V freq C ∧
      (∀ τ, (translatedProfile A (boostVelocity k) τ (τ • boostVelocity k)) ^ 2 •
        boostVelocity k ≠ 0) ∧
      (∀ h z, 0 < normSq ((movingChoquardSamples A V freq k h mesh z 0).1 0)) := by
  obtain ⟨a, ha, t₀, L, _, C, _, profile, horigin⟩ := choquard_weighted_standing_profile
  have h0 : choquardMatterProfile a t₀ 0 ≠ 0 := by rw [horigin]; positivity
  refine ⟨_, _, _, C, profile, fun τ => translating_nonzero_current h0 (boostVelocity_ne_zero hk)
    τ, ?_⟩
  intro h z
  rw [moving_initial_density]
  positivity

end
end C19Madelung
