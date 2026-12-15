/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187StrongPhysicalCutoff
public import LeanPool.C187.C187PhysicalHeatCutoffLimit
public import LeanPool.C187.C187PhysicalCutoffTimeIdentity
public import LeanPool.C187.C187CompactHilbertState

/-! The native ambient heat and the literal spatial pairing interface. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "J₀" => oscillatorHilbertState N M 0 0
local notation "State" => ConfigurationL2 N M

local notation "Bilin₀" => G₀ →L[ℝ] G₀ →L[ℝ] ℝ
local notation "Op" => State →L[ℝ] State

/-- Positive-time spatial testing of the literal uncut path against the
oscillator heat operator reconstructed from its shifted inverse. -/
def PhysicalUncutHeatPair (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (heat : ℝ≥0 → Op) : Prop :=
  ∀ {F ψ : Z → ℝ}, Continuous F → (∃ a : ℝ, ∀ x, |F x| ≤ a) →
    Integrable F → Integrable ψ →
    SeparatelyAntisymmetric (fun x : X => F (labeledPositions x)) →
    ∀ f k : State,
      ((f : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
      ((k : X → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x)) →
    ∀ t : ℝ≥0, 0 < (t : ℝ) →
      (∫ a : Z, ψ a * continuousConfigBrownianFeynmanKacValue a t
        (fun x => boundedCutoffPathTrap (N + M) ωx ωy x + g * pairPotential w x) F) =
      ⟪heat t f, k⟫_ℝ

/-- The native spectral heat on the exact real configuration space. -/
noncomputable def physicalCompactHeat (R : Op) (hPos : R.IsPositive)
    (hCompact : IsCompactOperator R) (s : ℝ) : ℝ≥0 → Op :=
  @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s

end C187.PassB
