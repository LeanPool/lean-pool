/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block12

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 10

The trees of 25 cases (2461 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [26, 29]. -/
noncomputable def tree10_0 : Cover.Tree Split :=
  .cert (certificate1578)

/-- The tree of the case [26, 30]. -/
noncomputable def tree10_1 : Cover.Tree Split :=
  .cert (certificate1579)

/-- The tree of the case [26, 39]. -/
noncomputable def tree10_2 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1580), .node (.cut 8 (1 / 2)) [.node (.cut 8 (1 / 4))
    [.cert (certificate1581), .node (.cut 8 (3 / 8)) [.cert (certificate1582), .cert
    (certificate1583)]], .cert (certificate1584)]]

/-- The tree of the case [26, 41]. -/
noncomputable def tree10_3 : Cover.Tree Split :=
  .cert (certificate1585)

/-- The tree of the case [26, 42]. -/
noncomputable def tree10_4 : Cover.Tree Split :=
  .cert (certificate1586)

/-- The tree of the case [26, 55]. -/
noncomputable def tree10_5 : Cover.Tree Split :=
  .cert (certificate1587)

/-- The tree of the case [27, 28]. -/
noncomputable def tree10_6 : Cover.Tree Split :=
  .cert (certificate1588)

/-- The tree of the case [27, 29]. -/
noncomputable def tree10_7 : Cover.Tree Split :=
  .cert (certificate1589)

/-- The tree of the case [27, 30]. -/
noncomputable def tree10_8 : Cover.Tree Split :=
  .cert (certificate1590)

/-- The tree of the case [27, 39]. -/
noncomputable def tree10_9 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1591), .cert (certificate1592)]

/-- The tree of the case [27, 41]. -/
noncomputable def tree10_10 : Cover.Tree Split :=
  .cert (certificate1593)

/-- The tree of the case [27, 42]. -/
noncomputable def tree10_11 : Cover.Tree Split :=
  .cert (certificate1594)

/-- The tree of the case [27, 55]. -/
noncomputable def tree10_12 : Cover.Tree Split :=
  .cert (certificate1595)

/-- The tree of the case [28, 29]. -/
noncomputable def tree10_13 : Cover.Tree Split :=
  .cert (certificate1596)

/-- The tree of the case [28, 30]. -/
noncomputable def tree10_14 : Cover.Tree Split :=
  .cert (certificate1597)

/-- The tree of the case [28, 31]. -/
noncomputable def tree10_15 : Cover.Tree Split :=
  .cert (certificate1598)

/-- The tree of the case [28, 32]. -/
noncomputable def tree10_16 : Cover.Tree Split :=
  .cert (certificate1599)

/-- The tree of the case [28, 33]. -/
noncomputable def tree10_17 : Cover.Tree Split :=
  .cert (certificate1600)

/-- The tree of the case [28, 34]. -/
noncomputable def tree10_18 : Cover.Tree Split :=
  .cert (certificate1601)

/-- The tree of the case [28, 35]. -/
noncomputable def tree10_19 : Cover.Tree Split :=
  .cert (certificate1602)

/-- The tree of the case [28, 36]. -/
noncomputable def tree10_20 : Cover.Tree Split :=
  .cert (certificate1603)

/-- The tree of the case [28, 41]. -/
noncomputable def tree10_21 : Cover.Tree Split :=
  .cert (certificate1604)

/-- The tree of the case [28, 42]. -/
noncomputable def tree10_22 : Cover.Tree Split :=
  .cert (certificate1605)

/-- The tree of the case [28, 44]. -/
noncomputable def tree10_23 : Cover.Tree Split :=
  .cert (certificate1606)

/-- The tree of the case [28, 45]. -/
noncomputable def tree10_24 : Cover.Tree Split :=
  .cert (certificate1607)

/-- The cases of chunk 10 with their trees. -/
noncomputable def chunk10 : List (List ℕ × Cover.Tree Split) :=
  [([26, 29], tree10_0),
    ([26, 30], tree10_1),
    ([26, 39], tree10_2),
    ([26, 41], tree10_3),
    ([26, 42], tree10_4),
    ([26, 55], tree10_5),
    ([27, 28], tree10_6),
    ([27, 29], tree10_7),
    ([27, 30], tree10_8),
    ([27, 39], tree10_9),
    ([27, 41], tree10_10),
    ([27, 42], tree10_11),
    ([27, 55], tree10_12),
    ([28, 29], tree10_13),
    ([28, 30], tree10_14),
    ([28, 31], tree10_15),
    ([28, 32], tree10_16),
    ([28, 33], tree10_17),
    ([28, 34], tree10_18),
    ([28, 35], tree10_19),
    ([28, 36], tree10_20),
    ([28, 41], tree10_21),
    ([28, 42], tree10_22),
    ([28, 44], tree10_23),
    ([28, 45], tree10_24)]

theorem chunk10_ok : chunk10.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
