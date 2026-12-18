/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.NormalizeRows
public import LeanPool.WhiteheadAsphericity.IdentitySystem.OneRow
public import LeanPool.WhiteheadAsphericity.IdentitySystem.SplicePlanar
public import LeanPool.WhiteheadAsphericity.IdentitySystem.WhiskerPlanar
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Cap

/-! Reduction from arbitrary words to the closed-diagram boundary statement. -/
@[expose] public section

namespace IdentitySystem
open Diagrams

variable {G : Type*} [Group G] {m : ℕ}

/-- The six realization operations require no exponent or boundary assumption. -/
theorem Diagrams.constructions (rows : Fin m → Row G m) : Constructions rows :=
  RemainingConstructions.complete {
    pos := Realized.row_pos rows
    neg := Realized.row_neg rows
    mul := Realized.mul
    conjGenerator := fun j _ h => h.conjGenerator j
    conjInverse := fun j _ h => h.conjInverse j }

/-- All geometry, cancellation and normalization are discharged here.
The only remaining input is the closed-diagram theorem for identity rows. -/
theorem target_of_closed_boundary
    (boundary : ∀ rows : Fin m → Row G m,
      (∀ i j, exponent (rows i).word j = if i = j then 1 else 0) → Boundary rows)
    (w : Fin m → Word G m) : target w := by
  apply target_of_rows _ w
  intro rows
  exact target_of_boundary rows (constructions rows)
    (fun h => (capGeometry h).cap) (boundary rows)

end IdentitySystem
