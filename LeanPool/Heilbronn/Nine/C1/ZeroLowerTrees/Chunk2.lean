/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block8

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 2

The sign trees of 1 word cases (3123 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [0, 3, 3, 5]. -/
noncomputable def coverTree88 : Cover.Tree Split :=
  .node (.tri 3 6 7) [.node (.tri 4 6 7) [.node (.tri 1 7 8) [.node (.tri 1 6 8) [.cert
    (certificate1090), .cert (certificate1091)], .node (.tri 0 6 8) [.node (.tri 6 7 8) [.cert
    (certificate1092), .cert (certificate1093)], .node (.tri 0 7 8) [.cert (certificate1094),
    .cert (certificate1095)]]], .cert (certificate1096)], .node (.tri 4 5 8) [.node (.tri 2 6 7)
    [.cert (certificate1097), .node (.tri 1 7 8) [.node (.tri 0 6 8) [.cert (certificate1098),
    .cert (certificate1099)], .node (.tri 0 6 8) [.cert (certificate1100), .node (.tri 0 7 8)
    [.cert (certificate1101), .cert (certificate1102)]]]], .node (.tri 2 6 7) [.cert
    (certificate1103), .node (.tri 0 6 8) [.cert (certificate1104), .node (.tri 3 5 8) [.cert
    (certificate1105), .cert (certificate1106)]]]]]

/-- The cases of chunk 2 with their trees. -/
noncomputable def chunk2 : List (List ℕ × Cover.Tree Split) :=
  [([0, 3, 3, 5], coverTree88)]

theorem chunk2_ok : chunk2.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
