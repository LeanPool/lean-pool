/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The DMOP coefficient assumptions (`eq:DMOP-structure`)

Subsection `ssec:DMOP`:
`a₀` is a Carathéodory vector field such that `a₀(x,z)·z ≥ ν₀|z|^p`,
`|a₀(x,z)| ≤ Λ₀(κ₀(x) + |z|^{p-1})` and `(a₀(x,z₁) - a₀(x,z₂))·(z₁ - z₂) > 0` for `z₁ ≠ z₂` "hold
for a.e. `x ∈ Ω` and all `z, z₁, z₂ ∈ ℝⁿ`, where `0 < ν₀ ≤ Λ₀` are fixed constants and
`κ₀ ∈ L^{p'}(Ω)` is a nonnegative function".

The predicate takes the fixed data `ν₀`, `Λ₀`, `κ₀` as arguments; their source ranges are
conjuncts, so the predicate is false outside the setting of the display. The body is the
`(DMOP-structure)` conjunct of the frozen `IsDMOPRenormalizedSolution` with the existential over
`(ν₀, Λ₀, κ₀)` opened: the frozen conjunct is `IsCaratheodory Ω a₀ ∧ ∃ ν₀ Λ₀ κ₀, …`, and it is
equivalent to `∃ ν₀ Λ₀ κ₀, SatisfiesDMOPStructure Ω p hp hpn a₀ ν₀ Λ₀ κ₀` by reordering
conjunctions. The standing range `2 < p < n` restricts the definition to the source carrier as in
the frozen `SatisfiesGrowth`. Lengths and dot products are the frozen Euclidean `len`, `dot`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:DMOP-structure`: `a₀` is a Carathéodory field satisfying
(DMOP-structure) with the constants `0 < ν₀ ≤ Λ₀` and the nonnegative `κ₀ ∈ L^{p'}(Ω)`. -/
def SatisfiesDMOPStructure {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (_hp : 2 < p) (_hpn : p < n) (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ν₀ Λ₀ : ℝ) (κ₀ : (Fin n → ℝ) → ℝ) : Prop :=
  IsCaratheodory Ω a₀ ∧ 0 < ν₀ ∧ ν₀ ≤ Λ₀ ∧
    MemLp κ₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ κ₀ x ∧
      (∀ z : Fin n → ℝ, ν₀ * len z ^ p ≤ dot (a₀ x z) z ∧
        len (a₀ x z) ≤ Λ₀ * (κ₀ x + len z ^ (p - 1))) ∧
      (∀ z₁ z₂ : Fin n → ℝ, z₁ ≠ z₂ → 0 < dot (a₀ x z₁ - a₀ x z₂) (z₁ - z₂))

end PLaplace.Paper

end
