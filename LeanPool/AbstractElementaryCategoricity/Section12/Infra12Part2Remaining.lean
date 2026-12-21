/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2Step

/-!
# Hole tip `infra_12_2_remaining`

Theorem 12.2 by induction on the number of axes. Each shape lifts above its own threshold.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Set

theorem infra_12_2_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D n L μ := by
  have full : ∀ k, ∀ {L' : Set (Finset (Fin k))}, Admissible k L' →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D k L' μ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k IH =>
      intro L' hL'
      exact infra_12_2_step K D hD hD0 hls0 k (fun m hm L'' hL'' => IH m hm hL'') hL'
  exact full n hL

end
end AEC
