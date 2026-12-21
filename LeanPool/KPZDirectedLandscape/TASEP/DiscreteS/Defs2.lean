/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import Mathlib.Data.PNat.Basic

/-! The free extended discrete factor of MQR (2.29). -/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The extended free discrete bar-S of (2.29), written as a finite coefficient. -/
noncomputable def discreteSBar (t : ℝ) (n : ℕ+) (x z : ℤ) : ℝ :=
  Real.exp (t / 2) * (2 : ℝ) ^ (z - x) *
    ∑ j ∈ Finset.range n.val,
      (-1 : ℝ) ^ j * polyChoose (z - x + n.val - 1) j *
        poissonCoeff t ((n.val : ℤ) - 1 - j)

end KPZDirectedLandscape.TASEP
