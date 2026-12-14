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

/-! # Seven-boundary interior cover, chunk 14

The trees of 1 cases (1546 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [22, 44]. -/
noncomputable def coverTree471 : Cover.Tree Split :=
  .node (.tri 1 7 8) [.cert (certificate1692), .node (.tri 2 7 8) [.cert (certificate1693), .node
    (.tri 3 7 8) [.cert (certificate1694), .node (.tri 6 7 8) [.node (.tri 4 7 8) [.node (.tri 5 7
    8) [.node (.tri 0 7 8) [.cert (certificate1695), .cert (certificate1696)], .cert
    (certificate1697)], .cert (certificate1698)], .node (.tri 5 7 8) [.node (.tri 4 7 8) [.node
    (.tri 0 7 8) [.cert (certificate1699), .cert (certificate1700)], .cert (certificate1701)],
    .cert (certificate1702)]]]]]

/-- The cases of chunk 14 with their trees. -/
noncomputable def chunk14 : List (List ℕ × Cover.Tree Split) :=
  [([22, 44], coverTree471)]

theorem chunk14_ok : chunk14.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
