/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block10
public import LeanPool.Heilbronn.Nine.CertificateData.Block9

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 12

The sign trees of 1 word cases (3099 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [3, 3, 5, 6]. -/
noncomputable def coverTree426 : Cover.Tree Split :=
  .node (.tri 4 5 8) [.node (.tri 1 5 7) [.node (.tri 3 5 6) [.cert (certificate1273), .cert
    (certificate1274)], .node (.tri 5 6 8) [.cert (certificate1275), .node (.tri 3 5 6) [.cert
    (certificate1276), .cert (certificate1277)]]], .node (.tri 1 5 7) [.cert (certificate1278),
    .node (.tri 3 5 6) [.node (.tri 1 6 7) [.cert (certificate1279), .node (.tri 4 5 6) [.cert
    (certificate1280), .cert (certificate1281)]], .node (.tri 1 6 7) [.node (.tri 0 5 7) [.node
    (.tri 4 6 8) [.cert (certificate1282), .cert (certificate1283)], .cert (certificate1284)],
    .node (.tri 0 5 7) [.node (.tri 2 5 6) [.node (.tri 1 5 6) [.cert (certificate1285), .cert
    (certificate1286)], .node (.tri 4 6 8) [.cert (certificate1287), .cert (certificate1288)]],
    .cert (certificate1289)]]]]]

/-- The cases of chunk 12 with their trees. -/
noncomputable def chunk12 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 5, 6], coverTree426)]

theorem chunk12_ok : chunk12.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
