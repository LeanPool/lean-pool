/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Opens

/-!
# Definitions for the even reflection

This file defines reflection in the last coordinate and the open upper half-space.

* `reflectLast x`: reflection of `x: Fin (k + 1) → ℝ` in its last coordinate.
* `upperHalfSpace k`: the open upper half-space `{x | 0 < x_last}`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- Reflection in the last coordinate: `(x', t) ↦ (x', -t)` (spec `R`). -/
def reflectLast {k : ℕ} (x : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Function.update x (Fin.last k) (-x (Fin.last k))

/-- The open upper half-space `{x | 0 < x_last}` of `ℝ^(k+1)`. -/
def upperHalfSpace (k : ℕ) : TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
  ⟨{x | 0 < x (Fin.last k)}, isOpen_lt continuous_const (continuous_apply (Fin.last k))⟩

end PLaplace

end
