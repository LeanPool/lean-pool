/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block8
public import LeanPool.Heilbronn.Nine.CertificateData.Block9

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 7

The sign trees of 1 word cases (3016 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [3, 3, 3, 5]. -/
noncomputable def coverTree244 : Cover.Tree Split :=
  .node .three [.node (.tri 5 6 8) [.cert (certificate1186), .node (.tri 0 6 8) [.cert
    (certificate1187), .node (.tri 1 5 6) [.cert (certificate1188), .cert (certificate1189)]]],
    .node (.tri 6 7 8) [.node (.tri 4 5 6) [.node (.tri 1 5 8) [.cert (certificate1190), .node
    (.tri 1 6 8) [.cert (certificate1191), .cert (certificate1192)]], .cert (certificate1193)],
    .node (.tri 0 5 8) [.node (.tri 4 5 6) [.node (.tri 1 6 8) [.cert (certificate1194), .cert
    (certificate1195)], .cert (certificate1196)], .node (.tri 5 6 8) [.cert (certificate1197),
    .node (.tri 4 5 6) [.cert (certificate1198), .cert (certificate1199)]]]], .node (.tri 1 7 8)
    [.node (.tri 1 6 8) [.node (.tri 1 5 8) [.cert (certificate1200), .cert (certificate1201)],
    .cert (certificate1202)], .cert (certificate1203)]]

/-- The cases of chunk 7 with their trees. -/
noncomputable def chunk7 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 3, 5], coverTree244)]

theorem chunk7_ok : chunk7.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
