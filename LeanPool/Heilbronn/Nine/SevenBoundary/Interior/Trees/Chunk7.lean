/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block11

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 7

The trees of 9 cases (2157 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [22, 31]. -/
noncomputable def coverTree244 : Cover.Tree Split :=
  .node (.cut 9 (1 / 2)) [.cert (certificate1506), .node (.tri 0 7 8) [.cert (certificate1507),
    .cert (certificate1508)]]

/-- The tree of the case [22, 32]. -/
noncomputable def coverTree245 : Cover.Tree Split :=
  .cert (certificate1509)

/-- The tree of the case [22, 33]. -/
noncomputable def coverTree246 : Cover.Tree Split :=
  .node (.tri 0 7 8) [.node (.cut 9 (1 / 2)) [.cert (certificate1510), .cert (certificate1511)],
    .cert (certificate1512)]

/-- The tree of the case [22, 34]. -/
noncomputable def coverTree247 : Cover.Tree Split :=
  .cert (certificate1513)

/-- The tree of the case [22, 35]. -/
noncomputable def coverTree248 : Cover.Tree Split :=
  .cert (certificate1514)

/-- The tree of the case [22, 36]. -/
noncomputable def coverTree249 : Cover.Tree Split :=
  .cert (certificate1515)

/-- The tree of the case [22, 41]. -/
noncomputable def coverTree250 : Cover.Tree Split :=
  .cert (certificate1516)

/-- The tree of the case [22, 42]. -/
noncomputable def coverTree251 : Cover.Tree Split :=
  .cert (certificate1517)

/-- The tree of the case [22, 45]. -/
noncomputable def coverTree252 : Cover.Tree Split :=
  .node (.cut 10 (1 / 2)) [.cert (certificate1518), .node (.cut 8 (1 / 2)) [.cert
    (certificate1519), .node (.cut 9 (1 / 2)) [.node (.cut 8 (3 / 4)) [.node (.cut 8 (5 / 8))
    [.cert (certificate1520), .cert (certificate1521)], .cert (certificate1522)], .cert
    (certificate1523)]]]

/-- The cases of chunk 7 with their trees. -/
noncomputable def chunk7 : List (List ℕ × Cover.Tree Split) :=
  [([22, 31], coverTree244),
    ([22, 32], coverTree245),
    ([22, 33], coverTree246),
    ([22, 34], coverTree247),
    ([22, 35], coverTree248),
    ([22, 36], coverTree249),
    ([22, 41], coverTree250),
    ([22, 42], coverTree251),
    ([22, 45], coverTree252)]

theorem chunk7_ok : chunk7.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
