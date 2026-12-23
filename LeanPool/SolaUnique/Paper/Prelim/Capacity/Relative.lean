/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue

/-! # Capacity: Relative -/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `capacity#relative`: the relative Sobolev `p`-capacity of
`E ⊆ closure Ω`, using neighborhoods open in the subtype topology of `closure Ω`. -/
noncomputable def relativeCapacity {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (_hpn : p < n)
    (E : Set (Fin n → ℝ)) (_hE : E ⊆ closure (Ω : Set (Fin n → ℝ))) : ENNReal :=
  letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  ⨅ (w : SobolevSpace Ω p)
    (_ : ∃ O : Set (closure (Ω : Set (Fin n → ℝ))),
      IsOpen O ∧ E ⊆ Subtype.val '' O ∧
        ∀ᵐ x ∂(volume.restrict (Subtype.val '' O ∩ (Ω : Set (Fin n → ℝ)))), 1 ≤ w.value x),
    ENNReal.ofReal (‖w‖ ^ p)

end PLaplace.Paper

end
