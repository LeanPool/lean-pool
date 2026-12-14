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

/-! # Mixed-caps one-lower cover, chunk 2 (generated)

1 cells, 2843 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 1, 0)`. -/
noncomputable def coverTree88 : Cover.Tree MSplit :=
  .node (.tri 0 6 7) [.node (.tri 4 5 8) [.node (.tri 5 7 8) [.cert (certificate253), .cert
    (certificate254)], .node (.tri 3 5 8) [.cert (certificate255), .node (.tri 5 6 8) [.cert
    (certificate256), .cert (certificate257)]]], .node (.tri 5 7 8) [.node (.tri 4 5 8) [.node
    (.tri 1 6 8) [.cert (certificate258), .cert (certificate259)], .node (.tri 3 5 8) [.cert
    (certificate260), .node (.tri 1 6 8) [.cert (certificate261), .cert (certificate262)]]], .node
    (.tri 1 6 8) [.cert (certificate263), .node (.tri 0 5 8) [.cert (certificate264), .cert
    (certificate265)]]]]

/-- The cells of chunk 2 with their trees. -/
noncomputable def chunk2 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((0, 1, 0), coverTree88)]

theorem chunk2_ok : chunk2.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
