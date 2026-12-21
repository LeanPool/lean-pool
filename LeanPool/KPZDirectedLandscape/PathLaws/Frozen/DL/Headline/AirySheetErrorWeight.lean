/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Airy sheet error weight -/

@[expose] public section

namespace PathLaws.DL.Draft

/-- The exponential weight of the supremum norm of an error field on the compact set. -/
noncomputable def airySheetErrorWeight (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (a : ℝ) (_ha : 1 < a) (o : C(ℝ × ℝ, ℝ)) : ℝ :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  a ^ (‖o.restrict K‖ ^ ((3 : ℝ) / 2))

end PathLaws.DL.Draft

end
