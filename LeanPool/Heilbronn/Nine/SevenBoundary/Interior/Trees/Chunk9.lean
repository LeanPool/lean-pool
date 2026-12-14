/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block11

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 9

The trees of 26 cases (2413 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [23, 55]. -/
noncomputable def tree9_0 : Cover.Tree Split :=
  .cert (certificate1550)

/-- The tree of the case [24, 25]. -/
noncomputable def tree9_1 : Cover.Tree Split :=
  .cert (certificate1551)

/-- The tree of the case [24, 26]. -/
noncomputable def tree9_2 : Cover.Tree Split :=
  .cert (certificate1552)

/-- The tree of the case [24, 27]. -/
noncomputable def tree9_3 : Cover.Tree Split :=
  .cert (certificate1553)

/-- The tree of the case [24, 28]. -/
noncomputable def tree9_4 : Cover.Tree Split :=
  .cert (certificate1554)

/-- The tree of the case [24, 31]. -/
noncomputable def tree9_5 : Cover.Tree Split :=
  .cert (certificate1555)

/-- The tree of the case [24, 32]. -/
noncomputable def tree9_6 : Cover.Tree Split :=
  .cert (certificate1556)

/-- The tree of the case [24, 33]. -/
noncomputable def tree9_7 : Cover.Tree Split :=
  .cert (certificate1557)

/-- The tree of the case [24, 34]. -/
noncomputable def tree9_8 : Cover.Tree Split :=
  .cert (certificate1558)

/-- The tree of the case [24, 35]. -/
noncomputable def tree9_9 : Cover.Tree Split :=
  .cert (certificate1559)

/-- The tree of the case [24, 36]. -/
noncomputable def tree9_10 : Cover.Tree Split :=
  .cert (certificate1560)

/-- The tree of the case [24, 44]. -/
noncomputable def tree9_11 : Cover.Tree Split :=
  .node (.cut 9 (1 / 2)) [.node (.cut 9 (1 / 4)) [.cert (certificate1561), .cert
    (certificate1562)], .cert (certificate1563)]

/-- The tree of the case [24, 45]. -/
noncomputable def tree9_12 : Cover.Tree Split :=
  .cert (certificate1564)

/-- The tree of the case [24, 46]. -/
noncomputable def tree9_13 : Cover.Tree Split :=
  .cert (certificate1565)

/-- The tree of the case [24, 48]. -/
noncomputable def tree9_14 : Cover.Tree Split :=
  .cert (certificate1566)

/-- The tree of the case [24, 49]. -/
noncomputable def tree9_15 : Cover.Tree Split :=
  .cert (certificate1567)

/-- The tree of the case [24, 50]. -/
noncomputable def tree9_16 : Cover.Tree Split :=
  .cert (certificate1568)

/-- The tree of the case [24, 55]. -/
noncomputable def tree9_17 : Cover.Tree Split :=
  .cert (certificate1569)

/-- The tree of the case [25, 28]. -/
noncomputable def tree9_18 : Cover.Tree Split :=
  .cert (certificate1570)

/-- The tree of the case [25, 29]. -/
noncomputable def tree9_19 : Cover.Tree Split :=
  .cert (certificate1571)

/-- The tree of the case [25, 30]. -/
noncomputable def tree9_20 : Cover.Tree Split :=
  .cert (certificate1572)

/-- The tree of the case [25, 39]. -/
noncomputable def tree9_21 : Cover.Tree Split :=
  .cert (certificate1573)

/-- The tree of the case [25, 41]. -/
noncomputable def tree9_22 : Cover.Tree Split :=
  .cert (certificate1574)

/-- The tree of the case [25, 42]. -/
noncomputable def tree9_23 : Cover.Tree Split :=
  .cert (certificate1575)

/-- The tree of the case [25, 55]. -/
noncomputable def tree9_24 : Cover.Tree Split :=
  .cert (certificate1576)

/-- The tree of the case [26, 28]. -/
noncomputable def tree9_25 : Cover.Tree Split :=
  .cert (certificate1577)

/-- The cases of chunk 9 with their trees. -/
noncomputable def chunk9 : List (List ℕ × Cover.Tree Split) :=
  [([23, 55], tree9_0),
    ([24, 25], tree9_1),
    ([24, 26], tree9_2),
    ([24, 27], tree9_3),
    ([24, 28], tree9_4),
    ([24, 31], tree9_5),
    ([24, 32], tree9_6),
    ([24, 33], tree9_7),
    ([24, 34], tree9_8),
    ([24, 35], tree9_9),
    ([24, 36], tree9_10),
    ([24, 44], tree9_11),
    ([24, 45], tree9_12),
    ([24, 46], tree9_13),
    ([24, 48], tree9_14),
    ([24, 49], tree9_15),
    ([24, 50], tree9_16),
    ([24, 55], tree9_17),
    ([25, 28], tree9_18),
    ([25, 29], tree9_19),
    ([25, 30], tree9_20),
    ([25, 39], tree9_21),
    ([25, 41], tree9_22),
    ([25, 42], tree9_23),
    ([25, 55], tree9_24),
    ([26, 28], tree9_25)]

theorem chunk9_ok : chunk9.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
