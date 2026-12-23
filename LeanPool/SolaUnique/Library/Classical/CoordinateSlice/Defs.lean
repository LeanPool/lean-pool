/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Definitions for the slice trace along one coordinate

This file defines the weak first partial derivative on a box and the continuous slice
representative.

Points of `ℝⁿ = ℝ^{m+1}` are split as `(r, y): ℝ × (Fin m → ℝ)` along the designated coordinate.
For `a < b` and `l i < h i` put `I = (a, b)`, `B = ∏ᵢ (lᵢ, hᵢ)`, `Q = I × B`,
`νI = volume.restrict I`, `νB = volume.restrict B` and `νQ = νI.prod νB`. The values `u` and the
first partial `g` are classes in `L¹(νQ)`. The weak identity in the first coordinate is
`HasWeakFirstPartialOnBox`. Slices take values in `L¹(νB)`; a continuous slice representative
`U: C([a, b], L¹(νB))` is related to `u` by `IsSliceRep`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace

/-- The weak first partial: `∫_Q u ∂₁ψ = -∫_Q g ψ` for every smooth test `ψ` with compact support
in `Q = (a, b) × ∏ᵢ (lᵢ, hᵢ)`. -/
def HasWeakFirstPartialOnBox {m : ℕ} (a b : ℝ) (l h : Fin m → ℝ)
    (u g : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))) : Prop :=
  ∀ ψ : ℝ × (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)) →
    ∫ z, u z * fderiv ℝ ψ z (1, 0) ∂((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) =
      -∫ z, g z * ψ z ∂((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))

/-- `U : C([a, b], L¹(B))` represents the slices of `u`: for a.e. `r ∈ (a, b)`, `U r` is the class
of `y ↦ u (r, y)`. -/
def IsSliceRep {m : ℕ} (a b : ℝ) (hab : a < b) (l h : Fin m → ℝ)
    (u : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (U : C(Set.Icc a b, Lp ℝ 1 (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))) :
    Prop :=
  ∀ᵐ r ∂volume.restrict (Set.Ioo a b),
    ⇑(U (Set.projIcc a b hab.le r)) =ᵐ[volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))]
      fun y => u (r, y)

end PLaplace

end
