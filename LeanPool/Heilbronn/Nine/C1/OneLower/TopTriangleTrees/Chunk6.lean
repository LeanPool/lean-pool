/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block7

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 6 (generated)

5 cells, 2582 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(2, 3, 1)`. -/
noncomputable def tree6_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 0 6 7) [.node (.tri 1 7 8) [.node (.tri 3 6 7) [.cert (certificate952), .cert
    (certificate956)], .node (.tri 3 6 7) [.cert (certificate954), .cert (certificate958)]], .node
    (.tri 1 7 8) [.node (.tri 3 6 7) [.cert (certificate953), .cert (certificate957)], .node (.tri
    3 6 7) [.cert (certificate955), .cert (certificate959)]]]

/-- The tree of the cell `(2, 3, 2)`. -/
noncomputable def tree6_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate960)

/-- The tree of the cell `(2, 3, 3)`. -/
noncomputable def tree6_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate961)

/-- The tree of the cell `(2, 3, 4)`. -/
noncomputable def tree6_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 0 6 7) [.node (.tri 2 6 8) [.node (.tri 3 6 7) [.cert (certificate962), .cert
    (certificate966)], .node (.tri 3 6 7) [.cert (certificate964), .cert (certificate968)]], .node
    (.tri 2 6 8) [.node (.tri 3 6 7) [.cert (certificate963), .cert (certificate967)], .node (.tri
    3 6 7) [.cert (certificate965), .cert (certificate969)]]]

/-- The tree of the cell `(2, 3, 5)`. -/
noncomputable def tree6_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate970)

/-- The cells of chunk 6 with their trees. -/
noncomputable def chunk6 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((2, 3, 1), tree6_0),
    ((2, 3, 2), tree6_1),
    ((2, 3, 3), tree6_2),
    ((2, 3, 4), tree6_3),
    ((2, 3, 5), tree6_4)]

theorem chunk6_ok : chunk6.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
