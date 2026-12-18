/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.CompleteMultipartiteListPacking.Solution

/-!
# List packing gaps in complete multipartite graphs

Source: url:https://github.com/linh-math-proofs/cambie-batenburg-davies-kang-2303-01246-p24/blob/a46e0a1102d88a79cae5f1717e2abfce93c6864e/RESEARCH_NOTE.pdf
Authors: Linh V. H. Le
Status: verified
Main declarations: `CambieBatenburgDaviesKang230301246.existsListPackingGapTwo_true`,
  `CambieBatenburgDaviesKang230301246.gmdFinGraph_gap_ge_two`,
  `CambieBatenburgDaviesKang230301246.gmdFinGraph_isChoosable`,
  `CambieBatenburgDaviesKang230301246.gmdFinGraph_not_isListPackable`
Tags: graph-coloring, list-packing, hall-marriage-theorem
MSC: 05C15, 05C70
-/
