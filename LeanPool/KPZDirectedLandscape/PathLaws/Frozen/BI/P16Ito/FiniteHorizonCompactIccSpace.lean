/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Finite horizon compact icc space -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

instance finiteHorizonCompactIccSpace (T : ℝ≥0) : CompactIccSpace (Set.Iic T) where
  isCompact_Icc := by
    intro s t
    exact isClosed_Iic.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
      (isCompact_Icc (a := s.val) (b := t.val))

end PathLaws

end
