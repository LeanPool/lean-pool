/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge

/-!
# Reflection of the packed wedge

Each reflected site is on the frozen finite carrier. Its height is the
finite sum of the packed coordinates with that site.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The packed wedge reflected about the anchor `c`. -/
noncomputable def packedReflectionWedge {k : ℕ} (h : TASEP.PackedWedge k)
    (c : ℝ) : FiniteWedge := by
  classical
  let f := fun i : Fin (k + 1) => c - h.time i
  exact ⟨Finset.univ.image f, Finset.univ_nonempty.image f,
    fun y => ∑ i, if f i = y.val then h.height i else 0⟩

end KPZDirectedLandscape.KPZFixedPoint
