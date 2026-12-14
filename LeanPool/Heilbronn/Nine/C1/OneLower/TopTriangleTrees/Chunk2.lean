/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block6

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 2 (generated)

3 cells, 2565 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(1, 1, 11)`. -/
noncomputable def coverTree88 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate844)

/-- The tree of the cell `(1, 1, 12)`. -/
noncomputable def coverTree89 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate845)

/-- The tree of the cell `(1, 1, 13)`. -/
noncomputable def coverTree90 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 0 6 7) [.node (.tri 3 6 7) [.node (.tri 4 6 8) [.node (.tri 5 7 8) [.cert
    (certificate846), .cert (certificate860)], .node (.tri 5 7 8) [.cert (certificate856), .cert
    (certificate850)]], .node (.tri 4 6 8) [.node (.tri 5 7 8) [.cert (certificate854), .cert
    (certificate848)], .node (.tri 5 7 8) [.cert (certificate858), .cert (certificate852)]]],
    .node (.tri 3 6 7) [.node (.tri 4 6 8) [.node (.tri 5 7 8) [.cert (certificate847), .cert
    (certificate861)], .node (.tri 5 7 8) [.cert (certificate857), .cert (certificate851)]], .node
    (.tri 4 6 8) [.node (.tri 5 7 8) [.cert (certificate855), .cert (certificate849)], .node (.tri
    5 7 8) [.cert (certificate859), .cert (certificate853)]]]]

/-- The cells of chunk 2 with their trees. -/
noncomputable def chunk2 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((1, 1, 11), coverTree88),
    ((1, 1, 12), coverTree89),
    ((1, 1, 13), coverTree90)]

theorem chunk2_ok : chunk2.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
