/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Head.Data
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.FrequencyMap

/-!
# The standing data of Part 4

Definitions only.

* `KAM.Head.Data` is the data of HEAD (`bp:p4:sec-data`) with the witness `L_h` of the
  nondegeneracy hypothesis; the fields are the frozen HEAD binders.
-/

@[expose] public noncomputable section

namespace KAM.Head

/-- The data of HEAD fixed in `bp:p4:sec-data` (blueprint L138–147), with the witness `L_h` of the
nondegeneracy hypothesis. The fields are the frozen HEAD binders verbatim. -/
structure Data {n : ℕ} (τ s₀ r₀ : ℝ) (B : Set (Fin n → ℝ)) (h : (Fin n → ℂ) → ℂ) (Lh : ℝ) :
    Prop where
  two_le : 2 ≤ n
  tau_gt : (n : ℝ) - 1 < τ
  s₀_pos : 0 < s₀
  r₀_pos : 0 < r₀
  isOpen : IsOpen B
  isBounded : Bornology.IsBounded B
  holo : DifferentiableOn ℂ h (actionNbhd B r₀)
  real : ∀ I : Fin n → ℝ, (fun i => (I i : ℂ)) ∈ actionNbhd B r₀ →
    (h fun i => (I i : ℂ)).im = 0
  nondeg : ∀ I ∈ closure B, ∀ J ∈ closure B,
    ‖I - J‖ ≤ Lh * ‖frequencyMap h I - frequencyMap h J‖

end KAM.Head

end
