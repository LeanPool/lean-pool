/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SmoothedOctagon
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_octagon_density :
    ReinhardtChallenge.IsConvexDisk ReinhardtChallenge.smoothedOctagon ∧
      (∀ x ∈ ReinhardtChallenge.smoothedOctagon, -x ∈ ReinhardtChallenge.smoothedOctagon) ∧
        ReinhardtChallenge.greatestPackingDensity ReinhardtChallenge.smoothedOctagon =
          (8 - 4 * √2 - Real.log 2) / (2 * √2 - 1) :=
  _root_.ReinhardtChallenge.octagon_density

public theorem problem_reinhardt :
    ∀ (K : Set (Fin 2 → ℝ)),
      ReinhardtChallenge.IsConvexDisk K →
        (∃ (c : Fin 2 → ℝ), ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
          (8 - 4 * √2 - Real.log 2) / (2 * √2 - 1) ≤
            ReinhardtChallenge.greatestPackingDensity K :=
  _root_.ReinhardtChallenge.reinhardt

public theorem problem_reinhardt_equality :
    ∀ (K : Set (Fin 2 → ℝ)),
      ReinhardtChallenge.IsConvexDisk K →
        (∃ (c : Fin 2 → ℝ), ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
          (ReinhardtChallenge.greatestPackingDensity K =
              (8 - 4 * √2 - Real.log 2) / (2 * √2 - 1) ↔
            ∃ (A : (Fin 2 → ℝ) ≃ᵃ[ℝ] Fin 2 → ℝ),
              K = (⇑A : (Fin 2 → ℝ) → Fin 2 → ℝ) '' ReinhardtChallenge.smoothedOctagon) :=
  _root_.ReinhardtChallenge.reinhardt_equality

public theorem problem_reinhardt_cost :
    ∀ (T : ℝ) (u : ℝ → Fin 3 → ℝ) (g X : ℝ → SmoothedPolygons.Mat2),
      SmoothedPolygons.IsStateTrajectory T u g X →
        g 0 = 1 →
          g T = SmoothedPolygons.R →
            X T = SmoothedPolygons.R⁻¹ * X 0 * SmoothedPolygons.R →
              √12 * ((8 - 4 * √2 - Real.log 2) / (2 * √2 - 1)) ≤
                SmoothedPolygons.reinhardtCost T X :=
  _root_.SmoothedOctagon.reinhardt_cost
