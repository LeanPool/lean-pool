/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# McShane extension of real Lipschitz functions

This file proves `PLaplace.exists_lipschitz_extension_real`: a real `K`-Lipschitz function on a
subset of a pseudometric space has a globally `K`-Lipschitz extension agreeing with it on the
subset. It is the exact specialization of Mathlib's McShane extension
`LipschitzOnWith.extend_real`.
-/

public section

open MeasureTheory

namespace PLaplace

/-- McShane: a real `K`-Lipschitz function on a subset of a pseudometric space has a globally
`K`-Lipschitz extension agreeing with it on the subset (Mathlib `LipschitzOnWith.extend_real`). -/
theorem exists_lipschitz_extension_real {A : Type*} [PseudoMetricSpace A]
    {U : Set A} {F : A → ℝ} {K : NNReal} (h : LipschitzOnWith K F U) :
    ∃ f : A → ℝ, LipschitzWith K f ∧ Set.EqOn F f U := by
  exact h.extend_real

end PLaplace

end
