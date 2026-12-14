/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block12

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 13

The trees of 19 cases (1699 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [39, 50]. -/
noncomputable def tree13_0 : Cover.Tree Split :=
  .cert (certificate1671)

/-- The tree of the case [39, 55]. -/
noncomputable def tree13_1 : Cover.Tree Split :=
  .cert (certificate1672)

/-- The tree of the case [41, 44]. -/
noncomputable def tree13_2 : Cover.Tree Split :=
  .cert (certificate1673)

/-- The tree of the case [41, 45]. -/
noncomputable def tree13_3 : Cover.Tree Split :=
  .cert (certificate1674)

/-- The tree of the case [41, 46]. -/
noncomputable def tree13_4 : Cover.Tree Split :=
  .cert (certificate1675)

/-- The tree of the case [41, 48]. -/
noncomputable def tree13_5 : Cover.Tree Split :=
  .cert (certificate1676)

/-- The tree of the case [41, 49]. -/
noncomputable def tree13_6 : Cover.Tree Split :=
  .cert (certificate1677)

/-- The tree of the case [41, 50]. -/
noncomputable def tree13_7 : Cover.Tree Split :=
  .cert (certificate1678)

/-- The tree of the case [41, 55]. -/
noncomputable def tree13_8 : Cover.Tree Split :=
  .cert (certificate1679)

/-- The tree of the case [42, 44]. -/
noncomputable def tree13_9 : Cover.Tree Split :=
  .cert (certificate1680)

/-- The tree of the case [42, 45]. -/
noncomputable def tree13_10 : Cover.Tree Split :=
  .cert (certificate1681)

/-- The tree of the case [42, 46]. -/
noncomputable def tree13_11 : Cover.Tree Split :=
  .cert (certificate1682)

/-- The tree of the case [42, 48]. -/
noncomputable def tree13_12 : Cover.Tree Split :=
  .cert (certificate1683)

/-- The tree of the case [42, 49]. -/
noncomputable def tree13_13 : Cover.Tree Split :=
  .cert (certificate1684)

/-- The tree of the case [42, 50]. -/
noncomputable def tree13_14 : Cover.Tree Split :=
  .cert (certificate1685)

/-- The tree of the case [42, 55]. -/
noncomputable def tree13_15 : Cover.Tree Split :=
  .cert (certificate1686)

/-- The tree of the case [44, 55]. -/
noncomputable def tree13_16 : Cover.Tree Split :=
  .node (.tri 4 7 8) [.cert (certificate1687), .cert (certificate1688)]

/-- The tree of the case [45, 55]. -/
noncomputable def tree13_17 : Cover.Tree Split :=
  .node (.tri 3 7 8) [.cert (certificate1689), .cert (certificate1690)]

/-- The tree of the case [46, 55]. -/
noncomputable def tree13_18 : Cover.Tree Split :=
  .cert (certificate1691)

/-- The cases of chunk 13 with their trees. -/
noncomputable def chunk13 : List (List ℕ × Cover.Tree Split) :=
  [([39, 50], tree13_0),
    ([39, 55], tree13_1),
    ([41, 44], tree13_2),
    ([41, 45], tree13_3),
    ([41, 46], tree13_4),
    ([41, 48], tree13_5),
    ([41, 49], tree13_6),
    ([41, 50], tree13_7),
    ([41, 55], tree13_8),
    ([42, 44], tree13_9),
    ([42, 45], tree13_10),
    ([42, 46], tree13_11),
    ([42, 48], tree13_12),
    ([42, 49], tree13_13),
    ([42, 50], tree13_14),
    ([42, 55], tree13_15),
    ([44, 55], tree13_16),
    ([45, 55], tree13_17),
    ([46, 55], tree13_18)]

theorem chunk13_ok : chunk13.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
