/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization

/-! # Geometric bounds for lift comparisons

The target can remain fixed throughout the induction. The source
projection need only preserve filtration layers, as long as the
specified trajectory belongs to the actual projected image.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 Module

namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

/-- The dimensions, grids, structure constants and layer bases use
the native logarithmic complexity convention. A basis adapted to all
layers is unnecessary at the input. -/
structure Data (D : RationalFilteredNilmanifold L s d)
    (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (k : ℕ) (p : ℝ) : Prop where
  source : D.GeometryComplexityLE p
  target : B.GeometryComplexityLE p
  height : ∀ i j, rationalLogHeight (B.basis.repr (π (D.basis j)) i) ≤ p
  layers : ∀ j x, x ∈ D.filtration.layer j → π x ∈ B.filtration.layer j
  kernel : finrank ℚ (LinearMap.ker π.toLinearMap) ≤ k

theorem Data.mono {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
    {π : L →ₗ⁅ℚ⁆ M} (h : Data D B π k p) {k' : ℕ} {p' : ℝ}
    (hk : k ≤ k') (hp : p ≤ p') : Data D B π k' p' :=
  ⟨h.source.mono _ hp, h.target.mono _ hp, fun i j => (h.height i j).trans hp,
    h.layers, h.kernel.trans hk⟩

end Chowla.LocalLift
