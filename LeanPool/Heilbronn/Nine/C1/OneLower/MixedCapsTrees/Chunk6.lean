/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block4

public import LeanPool.Heilbronn.Nine.C1.OneLower.MixedCapsModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Mixed-caps one-lower cover, chunk 6 (generated)

6 cells, 2251 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 2, 5)`. -/
noncomputable def coverTree217 : Cover.Tree MSplit :=
  .node (.tri 0 6 8) [.node (.tri 5 7 8) [.node (.tri 4 5 8) [.cert (certificate305), .cert
    (certificate306)], .cert (certificate307)], .node (.tri 2 7 8) [.node (.tri 6 7 8) [.cert
    (certificate308), .cert (certificate309)], .cert (certificate310)]]

/-- The tree of the cell `(1, 0, 2)`. -/
noncomputable def coverTree218 : Cover.Tree MSplit :=
  .cert (certificate311)

/-- The tree of the cell `(1, 0, 3)`. -/
noncomputable def coverTree219 : Cover.Tree MSplit :=
  .node (.tri 3 5 8) [.cert (certificate312), .cert (certificate313)]

/-- The tree of the cell `(1, 0, 4)`. -/
noncomputable def coverTree220 : Cover.Tree MSplit :=
  .cert (certificate314)

/-- The tree of the cell `(1, 0, 5)`. -/
noncomputable def coverTree221 : Cover.Tree MSplit :=
  .node (.tri 4 5 8) [.cert (certificate315), .node (.tri 3 7 8) [.cert (certificate316), .node
    (.tri 5 6 8) [.cert (certificate317), .cert (certificate318)]]]

/-- The tree of the cell `(1, 0, 6)`. -/
noncomputable def coverTree222 : Cover.Tree MSplit :=
  .cert (certificate319)

/-- The cells of chunk 6 with their trees. -/
noncomputable def chunk6 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((0, 2, 5), coverTree217),
    ((1, 0, 2), coverTree218),
    ((1, 0, 3), coverTree219),
    ((1, 0, 4), coverTree220),
    ((1, 0, 5), coverTree221),
    ((1, 0, 6), coverTree222)]

theorem chunk6_ok : chunk6.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
