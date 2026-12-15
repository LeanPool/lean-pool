/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11GroundSubtractedShortTime
public import LeanPool.C187.C187Eq11BoundedPhysicalEigenRep
public import LeanPool.C187.C187PhysicalHeatContinuous

/-! The positive-time physical form-dual heat row used in Eq. (11). -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

/-- The positive-time literal row is the continuous representative of
the form-dual transpose of the same native heat. -/
def NativePhysicalForcingRow (R : Op) (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (w : KatoPlane → ℝ) (φ : X → ℝ) (f : StrongDual ℝ G) : Prop :=
  let q : X → ℝ := fun x => ∫ y : X, @configurationHarmonicMehler N M ωx ωy t x y *
    (@configurationPairWeight N M w y * φ y)
  ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
    (J).comp lift = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t ∧
    (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
    q =ᵐ[volume] (D f : X → ℝ) ∧ Continuous q ∧
    (∀ x : X, Integrable (fun y : X => @configurationHarmonicMehler N M ωx ωy t x y *
      (@configurationPairWeight N M w y * φ y)) (volume : Measure X))

end C187.PassB
