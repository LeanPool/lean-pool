/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Definitions for bi-Lipschitz charts

There is no public Jacobian
helper; the chart statements bind their own local Jacobian matrix.

* `LipPair Ψ L₁ L₂`: `Ψ` is `L₁`-Lipschitz on its source and `Ψ.symm` is `L₂`-Lipschitz on its
  target, for the Euclidean length.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PLaplace

/-- `Ψ` is `L₁`-Lipschitz on its source and its inverse is `L₂`-Lipschitz on its target, for the
Euclidean length (spec `LipPair`). -/
def LipPair {n : ℕ} (Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (L₁ L₂ : ℝ≥0) : Prop :=
  (∀ x ∈ Ψ.source, ∀ y ∈ Ψ.source, len (Ψ x - Ψ y) ≤ (L₁ : ℝ) * len (x - y)) ∧
    ∀ x ∈ Ψ.target, ∀ y ∈ Ψ.target, len (Ψ.symm x - Ψ.symm y) ≤ (L₂ : ℝ) * len (x - y)

end PLaplace

end
