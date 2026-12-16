/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! Asymptotic predicates for planar first-passage percolation. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

/-- A real sequence is polylogarithmic: `|f n| ≤ C (log n)^B` for `n ≥ 2` (pl:3341). -/
def IsPolylog (f : ℕ → ℝ) : Prop :=
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n → |f n| ≤ C * Real.log n ^ B

/-- A family of sequences is polylogarithmic with common constants. -/
def IsPolylogFamily {ι : Type*} (f : ι → ℕ → ℝ) : Prop :=
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ i : ι, ∀ n : ℕ, 2 ≤ n → |f i n| ≤ C * Real.log n ^ B

/-- "With overwhelming probability at length `n`" (pl:238): the complements have probability
`O_D(n^{-D})` for every `D > 0`, uniformly over the family. -/
def HoldsWOP {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (len : ι → ℕ)
    (E : ι → Set Ω) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ i : ι, P (E i)ᶜ ≤ ENNReal.ofReal (C * (len i : ℝ) ^ (-D))

/-- A stretched exponential tail, uniform over a family (pl:3593, l:one). -/
def HasStretchedExpTail {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ι → Ω → ℝ) :
    Prop :=
  ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧
    ∀ i : ι, ∀ s : ℝ, 0 ≤ s → P {ω | s < X i ω} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^ κ))

end FPPCurvature
