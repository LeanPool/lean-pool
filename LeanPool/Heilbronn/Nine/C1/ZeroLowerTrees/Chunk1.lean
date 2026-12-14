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

/-! # Zero-lower C1 cover, chunk 1

The sign trees of 8 word cases (1512 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [0, 2, 3, 4]. -/
noncomputable def coverTree45 : Cover.Tree Split :=
  .cert (certificate1076)

/-- The sign tree of the case [0, 2, 3, 6]. -/
noncomputable def coverTree48 : Cover.Tree Split :=
  .cert (certificate1077)

/-- The sign tree of the case [0, 2, 3, 8]. -/
noncomputable def coverTree50 : Cover.Tree Split :=
  .cert (certificate1078)

/-- The sign tree of the case [0, 2, 3, 9]. -/
noncomputable def coverTree51 : Cover.Tree Split :=
  .cert (certificate1079)

/-- The sign tree of the case [0, 2, 4, 8]. -/
noncomputable def coverTree52 : Cover.Tree Split :=
  .cert (certificate1080)

/-- The sign tree of the case [0, 2, 6, 8]. -/
noncomputable def coverTree53 : Cover.Tree Split :=
  .cert (certificate1081)

/-- The sign tree of the case [0, 2, 8, 9]. -/
noncomputable def coverTree54 : Cover.Tree Split :=
  .cert (certificate1082)

/-- The sign tree of the case [0, 3, 3, 4]. -/
noncomputable def coverTree55 : Cover.Tree Split :=
  .node (.tri 3 6 7) [.node (.tri 6 7 8) [.cert (certificate1083), .cert (certificate1084)], .node
    (.tri 4 6 8) [.node (.tri 0 6 8) [.cert (certificate1085), .node (.tri 0 7 8) [.cert
    (certificate1086), .cert (certificate1087)]], .node (.tri 2 6 7) [.cert (certificate1088),
    .cert (certificate1089)]]]

/-- The cases of chunk 1 with their trees. -/
noncomputable def chunk1 : List (List ℕ × Cover.Tree Split) :=
  [([0, 2, 3, 4], coverTree45),
    ([0, 2, 3, 6], coverTree48),
    ([0, 2, 3, 8], coverTree50),
    ([0, 2, 3, 9], coverTree51),
    ([0, 2, 4, 8], coverTree52),
    ([0, 2, 6, 8], coverTree53),
    ([0, 2, 8, 9], coverTree54),
    ([0, 3, 3, 4], coverTree55)]

theorem chunk1_ok : chunk1.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
