/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block9

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 8

The sign trees of 1 word cases (1417 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [3, 3, 3, 6]. -/
noncomputable def coverTree275 : Cover.Tree Split :=
  .node .three [.node (.tri 4 5 8) [.cert (certificate1204), .cert (certificate1205)], .node (.tri
    4 6 8) [.node (.tri 1 6 7) [.node (.tri 0 6 8) [.cert (certificate1206), .node (.tri 5 6 8)
    [.cert (certificate1207), .cert (certificate1208)]], .cert (certificate1209)], .cert
    (certificate1210)], .node (.tri 6 7 8) [.cert (certificate1211), .cert (certificate1212)]]

/-- The cases of chunk 8 with their trees. -/
noncomputable def chunk8 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 3, 6], coverTree275)]

theorem chunk8_ok : chunk8.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
