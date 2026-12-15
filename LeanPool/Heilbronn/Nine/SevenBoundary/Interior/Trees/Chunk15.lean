/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block12

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 15

The trees of 1 cases (1434 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [24, 39]. -/
noncomputable def coverTree479 : Cover.Tree Split :=
  .node (.tri 0 7 8) [.cert (certificate1703), .node (.tri 3 7 8) [.node (.tri 1 7 8) [.cert
    (certificate1704), .node (.tri 2 7 8) [.node (.tri 4 7 8) [.node (.tri 5 7 8) [.cert
    (certificate1705), .node (.tri 6 7 8) [.cert (certificate1706), .cert (certificate1707)]],
    .cert (certificate1708)], .node (.tri 4 7 8) [.node (.tri 6 7 8) [.cert (certificate1709),
    .node (.tri 5 7 8) [.cert (certificate1710), .cert (certificate1711)]], .cert
    (certificate1712)]]], .cert (certificate1713)]]

/-- The cases of chunk 15 with their trees. -/
noncomputable def chunk15 : List (List ℕ × Cover.Tree Split) :=
  [([24, 39], coverTree479)]

theorem chunk15_ok : chunk15.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
