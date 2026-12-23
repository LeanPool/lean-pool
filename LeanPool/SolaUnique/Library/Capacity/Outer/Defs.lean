/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Definitions for the outer capacity

This file defines the smooth-test cost and the relative condenser capacity.

* `smoothCost D p K`: the smooth near-obstacle gradient cost of `K` in the open set `D`.
* `condenser D p E`: the condenser capacity of `E` relative to `D`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace PLaplace.Capacity

/-- The smooth near-obstacle gradient cost of `K` in the open set `D`: the infimum of
`∫_D |Dφ|^p` over smooth `φ` with compact support in `D` and `φ ≥ 1` on an open neighbourhood
`G` of `K` with `G ⊆ D`; `⊤` if there is no such `φ` (spec `smoothCost`). -/
noncomputable def smoothCost {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (K : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨅ (φ : (Fin n → ℝ) → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ)
    (_ : tsupport φ ⊆ (D : Set (Fin n → ℝ)))
    (_ : ∃ G : Set (Fin n → ℝ), IsOpen G ∧ K ⊆ G ∧ G ⊆ (D : Set (Fin n → ℝ)) ∧
      ∀ x ∈ G, 1 ≤ φ x),
    ∫⁻ x in (D : Set (Fin n → ℝ)),
      ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p)

/-- The condenser capacity of `E` relative to the open set `D`: the infimum over open `G` with
`E ⊆ G ⊆ D` of the supremum of `smoothCost D p K` over compact `K ⊆ G` (spec `condenser`). -/
noncomputable def condenser {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (E : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨅ (G : Set (Fin n → ℝ)) (_ : IsOpen G) (_ : E ⊆ G) (_ : G ⊆ (D : Set (Fin n → ℝ))),
    ⨆ (K : Set (Fin n → ℝ)) (_ : IsCompact K) (_ : K ⊆ G), smoothCost D p K

end PLaplace.Capacity

end
