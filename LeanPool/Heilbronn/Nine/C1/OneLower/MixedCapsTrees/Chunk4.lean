/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block3
public import LeanPool.Heilbronn.Nine.CertificateData.Block4

public import LeanPool.Heilbronn.Nine.C1.OneLower.MixedCapsModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Mixed-caps one-lower cover, chunk 4 (generated)

1 cells, 2761 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 1, 3)`. -/
noncomputable def coverTree150 : Cover.Tree MSplit :=
  .node (.tri 0 6 7) [.node (.tri 0 7 8) [.cert (certificate275), .cert (certificate276)], .node
    (.tri 2 7 8) [.node (.tri 4 5 8) [.node (.tri 6 7 8) [.cert (certificate277), .cert
    (certificate278)], .node (.tri 0 6 8) [.node (.tri 3 5 8) [.cert (certificate279), .node (.tri
    1 6 8) [.cert (certificate280), .node (.tri 6 7 8) [.cert (certificate281), .node (.tri 0 7 8)
    [.node (.tri 5 6 8) [.closed 0, .node (.tri 5 7 8) [.node .cut [.cert (certificate282), .cert
    (certificate283)], .closed 1]], .cert (certificate284)]]]], .node (.tri 3 5 8) [.cert
    (certificate285), .cert (certificate286)]]], .node (.tri 5 7 8) [.cert (certificate287), .cert
    (certificate288)]]]

/-- The cells of chunk 4 with their trees. -/
noncomputable def chunk4 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((0, 1, 3), coverTree150)]

theorem chunk4_ok : chunk4.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
