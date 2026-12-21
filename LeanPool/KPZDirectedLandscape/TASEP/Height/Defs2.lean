/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Particles2

/-!
# Packed height distribution

The distribution uses physical time twice the centering term in the unscaled
height, as in MQR (3.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The packed TASEP finite-dimensional height distribution at the scaled observation points. -/
noncomputable def packedCdf {k m : ℕ} (h : PackedWedge k) (ε t : Positive)
    (ξ a : Fin m → ℝ) : ℝ :=
  (law ⟨2 * t.val / (ε.val * Real.sqrt ε.val), by
    exact div_nonneg (mul_nonneg (by norm_num) t.property.le)
      (mul_nonneg ε.property.le (Real.sqrt_nonneg _))⟩
    (configOfSites (packedSites h ε))).real
    {y | ∀ i, packedHeight h ε t y (ξ i) ≤ a i}

end KPZDirectedLandscape.TASEP
