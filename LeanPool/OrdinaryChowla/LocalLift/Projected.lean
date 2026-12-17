/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.ProjectionBounds
public import LeanPool.OrdinaryChowla.Transport.Finite
public import LeanPool.OrdinaryChowla.Transport.Images

/-! # Finite transport on the projection of a restricted orbit

The actual image of the new source is used in the transport theorem.
No ambient quotient or change of the original target is required.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
namespace Chowla.LocalLift

open Transport (native_factor_finite native_image_spanned Controlled progression Quality cap)
open Direct (projectOrbit)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k X P H₀ H t : ℕ} {u : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- Uniform exponent from the finite factorization theorem at positive step. -/
def moveExponent (hs : 1 ≤ s) : ℕ := Classical.choose (native_factor_finite.{0} hs)

theorem moveExponent_two (hs : 1 ≤ s) : 2 ≤ moveExponent hs :=
  (Classical.choose_spec (native_factor_finite.{0} hs)).1

theorem Data.controlled (hs : 1 ≤ s) (A : Data D B π k u)
    (hH : H₀ ≤ H) (hlog : (H₀ : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log P)
    (hroom : Real.exp (power (moveExponent hs) u) ≤ H₀)
    (ht : (t : ℝ) ≤ Real.exp u) (hX : (X : ℝ) ≤ Real.exp u) :
    Controlled (progression B.filtration.realification)
      (projectOrbit D.filtration B.filtration π A.layers).range
      (Quality B.filtration B.basis H X)
      (Quality B.filtration B.basis ((P : ℝ) * H) (cap (moveExponent hs) u))
      (Quality B.filtration B.basis H (cap (moveExponent hs) u))
      P t 1 (cap (moveExponent hs) u) := by
  rw [projection_range]
  have hu := (Nat.cast_nonneg d).trans A.source.1
  exact (Classical.choose_spec (native_factor_finite.{0} hs)).2 u hu P H₀ H hH hlog
    hroom t ht B _ A.target X hX (native_image_spanned D A.source π.toLinearMap
      (fun i j => A.height j i))

end Chowla.LocalLift
