/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block11

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 8

The trees of 22 cases (2484 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [22, 46]. -/
noncomputable def tree8_0 : Cover.Tree Split :=
  .node (.cut 8 (1 / 2)) [.node (.cut 10 (1 / 2)) [.cert (certificate1524), .cert
    (certificate1525)], .node (.cut 10 (1 / 2)) [.node (.cut 9 (1 / 2)) [.cert (certificate1526),
    .cert (certificate1527)], .cert (certificate1528)]]

/-- The tree of the case [22, 48]. -/
noncomputable def tree8_1 : Cover.Tree Split :=
  .cert (certificate1529)

/-- The tree of the case [22, 49]. -/
noncomputable def tree8_2 : Cover.Tree Split :=
  .cert (certificate1530)

/-- The tree of the case [22, 50]. -/
noncomputable def tree8_3 : Cover.Tree Split :=
  .cert (certificate1531)

/-- The tree of the case [22, 55]. -/
noncomputable def tree8_4 : Cover.Tree Split :=
  .cert (certificate1532)

/-- The tree of the case [23, 25]. -/
noncomputable def tree8_5 : Cover.Tree Split :=
  .cert (certificate1533)

/-- The tree of the case [23, 26]. -/
noncomputable def tree8_6 : Cover.Tree Split :=
  .cert (certificate1534)

/-- The tree of the case [23, 27]. -/
noncomputable def tree8_7 : Cover.Tree Split :=
  .cert (certificate1535)

/-- The tree of the case [23, 28]. -/
noncomputable def tree8_8 : Cover.Tree Split :=
  .cert (certificate1536)

/-- The tree of the case [23, 31]. -/
noncomputable def tree8_9 : Cover.Tree Split :=
  .cert (certificate1537)

/-- The tree of the case [23, 32]. -/
noncomputable def tree8_10 : Cover.Tree Split :=
  .cert (certificate1538)

/-- The tree of the case [23, 33]. -/
noncomputable def tree8_11 : Cover.Tree Split :=
  .cert (certificate1539)

/-- The tree of the case [23, 34]. -/
noncomputable def tree8_12 : Cover.Tree Split :=
  .cert (certificate1540)

/-- The tree of the case [23, 35]. -/
noncomputable def tree8_13 : Cover.Tree Split :=
  .cert (certificate1541)

/-- The tree of the case [23, 36]. -/
noncomputable def tree8_14 : Cover.Tree Split :=
  .cert (certificate1542)

/-- The tree of the case [23, 39]. -/
noncomputable def tree8_15 : Cover.Tree Split :=
  .cert (certificate1543)

/-- The tree of the case [23, 44]. -/
noncomputable def tree8_16 : Cover.Tree Split :=
  .cert (certificate1544)

/-- The tree of the case [23, 45]. -/
noncomputable def tree8_17 : Cover.Tree Split :=
  .cert (certificate1545)

/-- The tree of the case [23, 46]. -/
noncomputable def tree8_18 : Cover.Tree Split :=
  .cert (certificate1546)

/-- The tree of the case [23, 48]. -/
noncomputable def tree8_19 : Cover.Tree Split :=
  .cert (certificate1547)

/-- The tree of the case [23, 49]. -/
noncomputable def tree8_20 : Cover.Tree Split :=
  .cert (certificate1548)

/-- The tree of the case [23, 50]. -/
noncomputable def tree8_21 : Cover.Tree Split :=
  .cert (certificate1549)

/-- The cases of chunk 8 with their trees. -/
noncomputable def chunk8 : List (List ℕ × Cover.Tree Split) :=
  [([22, 46], tree8_0),
    ([22, 48], tree8_1),
    ([22, 49], tree8_2),
    ([22, 50], tree8_3),
    ([22, 55], tree8_4),
    ([23, 25], tree8_5),
    ([23, 26], tree8_6),
    ([23, 27], tree8_7),
    ([23, 28], tree8_8),
    ([23, 31], tree8_9),
    ([23, 32], tree8_10),
    ([23, 33], tree8_11),
    ([23, 34], tree8_12),
    ([23, 35], tree8_13),
    ([23, 36], tree8_14),
    ([23, 39], tree8_15),
    ([23, 44], tree8_16),
    ([23, 45], tree8_17),
    ([23, 46], tree8_18),
    ([23, 48], tree8_19),
    ([23, 49], tree8_20),
    ([23, 50], tree8_21)]

theorem chunk8_ok : chunk8.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
