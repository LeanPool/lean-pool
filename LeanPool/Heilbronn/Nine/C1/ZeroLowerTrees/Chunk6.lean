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

/-! # Zero-lower C1 cover, chunk 6

The sign trees of 1 word cases (1835 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [3, 3, 3, 4]. -/
noncomputable def coverTree217 : Cover.Tree Split :=
  .node .three [.node (.tri 0 7 8) [.node (.tri 4 5 8) [.cert (certificate1174), .cert
    (certificate1175)], .node (.tri 4 5 8) [.cert (certificate1176), .cert (certificate1177)]],
    .node (.tri 4 5 6) [.node (.tri 0 7 8) [.node (.tri 5 6 8) [.cert (certificate1178), .cert
    (certificate1179)], .node (.tri 1 6 7) [.cert (certificate1180), .node (.tri 4 6 8) [.cert
    (certificate1181), .cert (certificate1182)]]], .cert (certificate1183)], .node (.tri 4 5 7)
    [.cert (certificate1184), .cert (certificate1185)]]

/-- The cases of chunk 6 with their trees. -/
noncomputable def chunk6 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 3, 4], coverTree217)]

theorem chunk6_ok : chunk6.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
