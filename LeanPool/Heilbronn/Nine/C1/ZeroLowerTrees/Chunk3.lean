/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block8

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 3

The sign trees of 5 word cases (1553 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [0, 3, 3, 6]. -/
noncomputable def tree3_0 : Cover.Tree Split :=
  .node (.tri 3 6 7) [.cert (certificate1107), .node (.tri 2 6 7) [.cert (certificate1108), .cert
    (certificate1109)]]

/-- The sign tree of the case [0, 3, 3, 7]. -/
noncomputable def tree3_1 : Cover.Tree Split :=
  .node (.tri 3 6 7) [.cert (certificate1110), .node (.tri 0 7 8) [.node (.tri 2 6 7) [.cert
    (certificate1111), .cert (certificate1112)], .node (.tri 4 5 8) [.node (.tri 2 6 7) [.cert
    (certificate1113), .cert (certificate1114)], .cert (certificate1115)]]]

/-- The sign tree of the case [0, 3, 3, 9]. -/
noncomputable def tree3_2 : Cover.Tree Split :=
  .cert (certificate1116)

/-- The sign tree of the case [0, 3, 3, 10]. -/
noncomputable def tree3_3 : Cover.Tree Split :=
  .cert (certificate1117)

/-- The sign tree of the case [0, 3, 4, 5]. -/
noncomputable def tree3_4 : Cover.Tree Split :=
  .cert (certificate1118)

/-- The cases of chunk 3 with their trees. -/
noncomputable def chunk3 : List (List ℕ × Cover.Tree Split) :=
  [([0, 3, 3, 6], tree3_0),
    ([0, 3, 3, 7], tree3_1),
    ([0, 3, 3, 9], tree3_2),
    ([0, 3, 3, 10], tree3_3),
    ([0, 3, 4, 5], tree3_4)]

theorem chunk3_ok : chunk3.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
