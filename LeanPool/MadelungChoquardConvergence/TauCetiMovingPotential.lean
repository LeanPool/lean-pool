/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module

public import LeanPool.MadelungChoquardConvergence.MovingChoquardConvergence
public import LeanPool.SchrodingerPoissonConvergence.TauCetiRadialPotential
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.RadialPotential

/-! # Transport of the independently identified native Coulomb regulator -/

@[expose] public section

namespace C19Madelung
open Complex Filter Finset LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
  Stage1Native.SharedAction MeasureTheory
open scoped Topology
noncomputable section

/-- Translating the actual radial profile translates its independent Coulomb
potential, because Lebesgue measure is invariant under spatial translation. -/
theorem translated_newtonian_kernel
    {A V : MacroPoint → ℝ}
    (H : ∀ x : EuclideanSpace ℝ (Fin 3),
      V (fun i => x i) = -(19 / 12 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3),
        TauCeti.newtonianKernel 3 (x-y) * (A (fun i => y i))^2)
    (velocity : MacroPoint) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    translatedProfile V velocity τ (fun i => x i) =
      -(19 / 12 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3),
        TauCeti.newtonianKernel 3 (x-y) *
          (translatedProfile A velocity τ (fun i => y i))^2 := by
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (τ • velocity)
  have hx : (fun i => x i) - τ • velocity = fun i => (x-z) i := by
    ext i
    rfl
  rw [translatedProfile, hx, H (x-z)]
  congr 1
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun y : EuclideanSpace ℝ (Fin 3) => TauCeti.newtonianKernel 3 (x-y) *
      (translatedProfile A velocity τ (fun i => y i))^2) z]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  have h₁ : x - (y+z) = x-z-y := by abel
  have h₂ : (fun i => (y+z) i) - τ • velocity = (fun i => y i) := by
    ext i
    change y i + (τ * velocity i) - τ * velocity i = y i
    ring
  rw [h₁, translatedProfile, h₂]

/-- One actual nonzero occupied profile has a transported independent Coulomb
regulator and is tracked by unchanged native dynamics over every fixed chosen
slow-time interval. -/
theorem exists_live_moving_newtonian_kernel {k T : ℝ} (hk : k ≠ 0) (hT : 0 < T) :
    ∃ A V : MacroPoint → ℝ, ∃ freq C : ℝ, StandingWeightedProfile A V freq C ∧
      (∀ τ, (translatedProfile A (boostVelocity k) τ (τ • boostVelocity k)) ^ 2 •
        boostVelocity k ≠ 0) ∧
      (∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        translatedProfile V (boostVelocity k) τ (fun i => x i) =
          -(19/12 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3),
            TauCeti.newtonianKernel 3 (x-y) *
              (translatedProfile A (boostVelocity k) τ (fun i => y i))^2) ∧
      ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ limit > 0, ∃ E > 0,
        ∀ {t h : ℝ}, 0 < t → t ≤ limit → 0 < h → h ≤ 1 / 32 →
          h ≤ (b * t) ^ 2 → h ≤ t ^ 3 → ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) * (h * t ^ 4) ≤ T →
            let ref := movingChoquardSamples A V freq k h ((b * t) ^ 2) (carrierStep h)
            let live := (launchFromComparison h ref).layer
            (∀ n ≤ N + 1, ∀ i,
              ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ E * t ∧
              ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ E * t) ∧
            ∀ n ≤ N,
              BondBound 2 (fun i => (live (n + 1)).1 i - (ref (n + 1)).1 i) (E * t ^ 5) ∧
              BondBound 2 (fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i) (E * t ^ 5) := by
  obtain ⟨a, _, t₀, L, _, C, _, profile, hA, hK⟩ := choquard_native_newtonian_kernel
  exact ⟨_, _, _, C, profile, fun τ => translating_nonzero_current hA (boostVelocity_ne_zero hk) τ,
    fun τ x => translated_newtonian_kernel hK (boostVelocity k) τ x,
    live_tracks_moving_choquard profile k T hT⟩

end
end C19Madelung
