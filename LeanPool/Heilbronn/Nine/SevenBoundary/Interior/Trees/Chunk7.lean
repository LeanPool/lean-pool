/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree7_0 : Cover.Tree Split :=
  .node (.cut 9 (1 / 2)) [.cert (certificate1506), .node (.tri 0 7 8) [.cert (certificate1507),
    .cert (certificate1508)]]

/-- The tree of the case [22, 32]. -/
noncomputable def tree7_1 : Cover.Tree Split :=
  .cert (certificate1509)

/-- The tree of the case [22, 33]. -/
noncomputable def tree7_2 : Cover.Tree Split :=
  .node (.tri 0 7 8) [.node (.cut 9 (1 / 2)) [.cert (certificate1510), .cert (certificate1511)],
    .cert (certificate1512)]

/-- The tree of the case [22, 34]. -/
noncomputable def tree7_3 : Cover.Tree Split :=
  .cert (certificate1513)

/-- The tree of the case [22, 35]. -/
noncomputable def tree7_4 : Cover.Tree Split :=
  .cert (certificate1514)

/-- The tree of the case [22, 36]. -/
noncomputable def tree7_5 : Cover.Tree Split :=
  .cert (certificate1515)

/-- The tree of the case [22, 41]. -/
noncomputable def tree7_6 : Cover.Tree Split :=
  .cert (certificate1516)

/-- The tree of the case [22, 42]. -/
noncomputable def tree7_7 : Cover.Tree Split :=
  .cert (certificate1517)

/-- The tree of the case [22, 45]. -/
noncomputable def tree7_8 : Cover.Tree Split :=
  .node (.cut 10 (1 / 2)) [.cert (certificate1518), .node (.cut 8 (1 / 2)) [.cert
    (certificate1519), .node (.cut 9 (1 / 2)) [.node (.cut 8 (3 / 4)) [.node (.cut 8 (5 / 8))
    [.cert (certificate1520), .cert (certificate1521)], .cert (certificate1522)], .cert
    (certificate1523)]]]

/-- The cases of chunk 7 with their trees. -/
noncomputable def chunk7 : List (List ℕ × Cover.Tree Split) :=
  [([22, 31], tree7_0),
    ([22, 32], tree7_1),
    ([22, 33], tree7_2),
    ([22, 34], tree7_3),
    ([22, 35], tree7_4),
    ([22, 36], tree7_5),
    ([22, 41], tree7_6),
    ([22, 42], tree7_7),
    ([22, 45], tree7_8)]

theorem chunk7_ok : chunk7.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
