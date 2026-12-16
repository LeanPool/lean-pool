/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block7

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 7 (generated)

1 cells, 2670 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(2, 3, 6)`. -/
noncomputable def coverTree244 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 0 6 7) [.node (.tri 1 7 8) [.node (.tri 2 6 8) [.node (.tri 3 6 7) [.cert
    (certificate971), .cert (certificate986)], .node (.tri 3 6 7) [.cert (certificate982), .cert
    (certificate975)]], .node (.tri 2 6 8) [.node (.tri 3 6 7) [.node (.tri 6 7 8) [.cert
    (certificate980), .cert (certificate979)], .cert (certificate973)], .node (.tri 3 6 7) [.cert
    (certificate984), .cert (certificate977)]]], .node (.tri 1 7 8) [.node (.tri 2 6 8) [.node
    (.tri 3 6 7) [.cert (certificate972), .cert (certificate987)], .node (.tri 3 6 7) [.cert
    (certificate983), .cert (certificate976)]], .node (.tri 2 6 8) [.node (.tri 3 6 7) [.cert
    (certificate981), .cert (certificate974)], .node (.tri 3 6 7) [.cert (certificate985), .cert
    (certificate978)]]]]

/-- The cells of chunk 7 with their trees. -/
noncomputable def chunk7 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((2, 3, 6), coverTree244)]

theorem chunk7_ok : chunk7.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
