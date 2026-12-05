/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SignedOccupationHeatCore
public import LeanPool.C187.C187CompactResolventHeat
public import Mathlib.Tactic.Positivity

/-! Matching occupation eigenactions identifies a bounded heat candidate on the physical sector. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace C187.PassB

variable {N M : ℕ}

local notation "H" => ConfigurationL2 N M
local notation "I" => Fin (N + M) → C187.Occupation.Orbital
local notation "Op" => H →L[ℝ] H

attribute [local irreducible] compactResolventHeat in
/-- A bounded candidate with the oscillator heat multiplier on each signed
Hermite mode agrees with the spectral heat of the matching inverse on the
whole physical sector. The inverse and candidate are supplied as operators. -/
theorem compactResolventHeat_eqOn_sector_of_signedHermite {ωx ωy s : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s) :
    let f := fun j n => normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy j) n
    ∀ (hc : ∀ j n, Continuous (f j n)) (hf : ∀ j n, MemLp (f j n) 2 volume)
      (R : Op) (hCompact : IsCompactOperator R) (hSymm : R.IsSymmetric) (t : ℝ≥0) (K : Op),
      (∀ a : I, R (signedOccupationSum hc hf a) =
        (labeledOccupationEnergy ωx ωy a + s)⁻¹ • signedOccupationSum hc hf a) →
      (∀ a : I, K (signedOccupationSum hc hf a) =
        Real.exp (-((t : ℝ) * labeledOccupationEnergy ωx ωy a)) •
          signedOccupationSum hc hf a) →
      Set.EqOn (@compactResolventHeat H _ _ _ R hCompact hSymm s t) K
        (antisymmetricConfigurationSubmodule N M : Set H) := by
  intro f hc hf R hCompact hSymm t K hInv hCandidate
  let C : Op := @compactResolventHeat H _ _ _ R hCompact hSymm s t
  change Set.EqOn C K (antisymmetricConfigurationSubmodule N M : Set H)
  apply boundedOperators_eqOn_sector_of_signedHermite hx hy hc hf C K
  intro a
  let e := labeledOccupationEnergy ωx ωy a
  let u : H := signedOccupationSum hc hf a
  have he : 0 ≤ e := by
    unfold e labeledOccupationEnergy
    apply Finset.sum_nonneg
    intro i _
    unfold C187.Occupation.orbitalEnergy
    positivity
  have hr : 0 < (e + s)⁻¹ := inv_pos.mpr (add_pos_of_nonneg_of_pos he hs)
  change C u = K u
  calc
    _ = Real.exp (-((t : ℝ) * (((e + s)⁻¹)⁻¹ - s))) • u :=
      @compactResolventHeat_apply_positive_eigenvector H _ _ _
        R hCompact hSymm s t (e + s)⁻¹ hr u (hInv a)
    _ = Real.exp (-((t : ℝ) * e)) • u := by rw [inv_inv, add_sub_cancel_right]
    _ = _ := (hCandidate a).symm

end C187.PassB
