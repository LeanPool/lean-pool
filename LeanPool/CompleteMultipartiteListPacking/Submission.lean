/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.CompleteMultipartiteListPacking.Solution
meta import LeanPoolLinters.Challenge

/-! # List packing gaps in complete multipartite graphs -/

challenge_pair

open CambieBatenburgDaviesKang230301246

public theorem list_packing_gap :
    ExistsListPackingGapTwo :=
  CambieBatenburgDaviesKang230301246.existsListPackingGapTwo_true

public theorem multipartite_gap :
    ∀ (m d : ℕ), 4 ≤ d → 10 * d ≤ m + 16 →
      listChromaticNumber (gmdFinGraph m d) + 1 < listPackingNumber (gmdFinGraph m d) :=
  CambieBatenburgDaviesKang230301246.gmdFinGraph_gap_ge_two

public theorem multipartite_choosable :
    ∀ (m d : ℕ), 1 ≤ m → 10 * d ≤ m + 16 →
      IsChoosable (gmdFinGraph m d) (m + d) :=
  CambieBatenburgDaviesKang230301246.gmdFinGraph_isChoosable

public theorem multipartite_not_packable :
    ∀ (m d : ℕ), 1 ≤ m → 1 ≤ d →
      ¬ IsListPackable (gmdFinGraph m d) (m + (4 * d + 2) / 3 - 1) :=
  CambieBatenburgDaviesKang230301246.gmdFinGraph_not_isListPackable
