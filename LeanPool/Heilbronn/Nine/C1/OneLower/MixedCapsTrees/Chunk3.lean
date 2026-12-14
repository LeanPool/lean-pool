/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block3

public import LeanPool.Heilbronn.Nine.C1.OneLower.MixedCapsModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Mixed-caps one-lower cover, chunk 3 (generated)

2 cells, 1755 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 1, 1)`. -/
noncomputable def coverTree120 : Cover.Tree MSplit :=
  .cert (certificate266)

/-- The tree of the cell `(0, 1, 2)`. -/
noncomputable def coverTree121 : Cover.Tree MSplit :=
  .node (.tri 6 7 8) [.node (.tri 0 6 7) [.node (.tri 3 5 8) [.cert (certificate267), .cert
    (certificate268)], .node (.tri 4 6 8) [.node (.tri 3 5 8) [.cert (certificate269), .cert
    (certificate270)], .cert (certificate271)]], .node (.tri 1 6 8) [.cert (certificate272), .node
    (.tri 0 7 8) [.cert (certificate273), .cert (certificate274)]]]

/-- The cells of chunk 3 with their trees. -/
noncomputable def chunk3 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((0, 1, 1), coverTree120),
    ((0, 1, 2), coverTree121)]

theorem chunk3_ok : chunk3.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
