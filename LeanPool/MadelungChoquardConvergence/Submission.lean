/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.MadelungChoquardConvergence.NativeMomentum
public import LeanPool.MadelungChoquardConvergence.ContinuumStress
public import LeanPool.MadelungChoquardConvergence.MovingChoquardConvergence
public import LeanPool.MadelungChoquardConvergence.TauCetiMovingPotential
meta import LeanPoolLinters.Challenge

/-! # Native momentum, Madelung stress, and live moving convergence -/

challenge_pair

open Complex Finset LeanDirac C19Core.CoarseGraining C19SchrodingerPoisson
open Stage1Native.SharedAction C19Madelung

public theorem problem_live_local_momentum_balance :
    ∀ (u : Launch) (n : ℕ) (axis : Fin 3) (i : CubicSite),
      directionalMomentum axis (u.area (n + 2)) i -
          directionalMomentum axis (u.area (n + 1)) i =
        directionalMomentum axis (u.driftArea n) i -
            directionalMomentum axis (u.area (n + 1)) i +
          (∑ d : C19Neighbor, (c19Coord axis d : ℝ) *
            currentIncrement (u.driftArea n) (u.forceAreaShift n) i d) / 24 :=
  C19Madelung.Launch.live_local_momentum_balance

public theorem problem_stress_madelung :
    ∀ (A : MatterJet) (a b : Fin 3), A.density ≠ 0 →
      A.stress a b = 2 * kinetic * A.current a * A.current b / A.density +
        A.quantumStress a b := C19Madelung.MatterJet.stress_madelung

public theorem problem_exists_live_moving_choquard :
    ∀ {k T : ℝ}, k ≠ 0 → 0 < T →
      ∃ A V : MacroPoint → ℝ, ∃ freq C : ℝ, StandingWeightedProfile A V freq C ∧
        (∀ τ, (translatedProfile A (boostVelocity k) τ (τ • boostVelocity k)) ^ 2 •
          boostVelocity k ≠ 0) ∧
        ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ limit > 0, ∃ E > 0,
          ∀ {t h : ℝ}, 0 < t → t ≤ limit → 0 < h → h ≤ 1 / 32 →
            h ≤ (b * t) ^ 2 → h ≤ t ^ 3 →
            ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) * (h * t ^ 4) ≤ T →
              let ref := movingChoquardSamples A V freq k h ((b * t) ^ 2) (carrierStep h)
              let live := (launchFromComparison h ref).layer
              (∀ n ≤ N + 1, ∀ i,
                ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ E * t ∧
                ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ E * t) ∧
              ∀ n ≤ N,
                BondBound 2 (fun i => (live (n + 1)).1 i - (ref (n + 1)).1 i) (E * t ^ 5) ∧
                BondBound 2 (fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i) (E * t ^ 5) :=
  C19Madelung.exists_live_moving_choquard

open MeasureTheory

public theorem problem_exists_live_moving_newtonian_kernel :
    ∀ {k T : ℝ} (_ : k ≠ 0) (_ : 0 < T),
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
              BondBound 2 (fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i) (E * t ^ 5) :=
  C19Madelung.exists_live_moving_newtonian_kernel
