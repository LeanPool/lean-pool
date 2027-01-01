/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.UVS
import LeanPool.SolaUnique.Library.Common.Potential.CapApproximation

/-! # UVS: Shift -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:UVS#shift`: for the fixed superharmonic representatives of the
first two nonnegative-data limits, one real shift makes both at least one on the closure of `Q'`. -/
theorem eq_UVS.shift {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I (by omega) mSeq vSeq)
    (_hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (_hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (_hv₁ : IsLocalFluxLimit Q p hp hpn (vSeq ⟨0, by omega⟩) v₁ H₁)
    (_hv₂ : IsLocalFluxLimit Q p hp hpn (vSeq ⟨1, by omega⟩) v₂ H₂)
    (u₁ u₂ : (Fin n → ℝ) → EReal)
    (hu₁ : IsSuperharmonic Q p hp hpn b hL.1 u₁)
    (_hae₁ : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u₁ x = (v₁ x : EReal))
    (hu₂ : IsSuperharmonic Q p hp hpn b hL.1 u₂)
    (_hae₂ : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u₂ x = (v₂ x : EReal))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ))
    (hcompact : IsCompact (closure (Q' : Set (Fin n → ℝ))))
    (hsubset : closure (Q' : Set (Fin n → ℝ)) ⊆ Q) :
    ∃ cStar : ℝ, ∀ x ∈ closure (Q' : Set (Fin n → ℝ)), 1 ≤ u₁ x + cStar ∧ 1 ≤ u₂ x + cStar := by
  obtain ⟨m₁, hm₁⟩ := exists_lower_bound hcompact (fun x hx => hu₁.1 x (hsubset hx))
    (hu₁.2.1.mono hsubset)
  obtain ⟨m₂, hm₂⟩ := exists_lower_bound hcompact (fun x hx => hu₂.1 x (hsubset hx))
    (hu₂.2.1.mono hsubset)
  let m := min m₁ m₂
  let cStar := max 1 (1 - m)
  have hc : 1 ≤ m + cStar := by
    have hle : 1 - m ≤ cStar := le_max_right _ _
    linarith only [hle]
  have hshift (y : EReal) (hy : (m : EReal) ≤ y) : 1 ≤ y + cStar := calc
    1 ≤ ((m + cStar : ℝ) : EReal) := by
      rwa [← EReal.coe_one, EReal.coe_le_coe_iff]
    _ = (m : EReal) + cStar := EReal.coe_add _ _
    _ ≤ y + cStar := add_le_add_left hy _
  have hmin₁ : (m : EReal) ≤ (m₁ : EReal) := EReal.coe_le_coe_iff.mpr (min_le_left _ _)
  have hmin₂ : (m : EReal) ≤ (m₂ : EReal) := EReal.coe_le_coe_iff.mpr (min_le_right _ _)
  exact ⟨cStar, fun x hx => ⟨hshift _ (hmin₁.trans (hm₁ x hx)), hshift _ (hmin₂.trans (hm₂ x hx))⟩⟩

end PLaplace.Paper

end
