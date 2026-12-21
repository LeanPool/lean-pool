/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.TimeInterval
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Order.Cadlag

/-! # Path -/

@[expose] public section

namespace PathLaws.DL

/-- An antitone càdlàg row path with the prescribed starting and ending rows. -/
def Path (k : ℕ) (ℓ : ℤ) (xy : TimeInterval) :=
  {π : Set.Icc xy.val.1 xy.val.2 → ℤ //
    Antitone π ∧ IsCadlag π ∧
      π ⟨xy.val.1, le_rfl, xy.property⟩ ≤ ℓ ∧
      π ⟨xy.val.2, xy.property, le_rfl⟩ = ℓ - (k : ℤ)}

end PathLaws.DL

end
