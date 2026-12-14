/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block11

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 6

The trees of 27 cases (2360 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [15, 42]. -/
noncomputable def tree6_0 : Cover.Tree Split :=
  .cert (certificate1479)

/-- The tree of the case [15, 55]. -/
noncomputable def tree6_1 : Cover.Tree Split :=
  .cert (certificate1480)

/-- The tree of the case [16, 22]. -/
noncomputable def tree6_2 : Cover.Tree Split :=
  .cert (certificate1481)

/-- The tree of the case [16, 23]. -/
noncomputable def tree6_3 : Cover.Tree Split :=
  .cert (certificate1482)

/-- The tree of the case [16, 24]. -/
noncomputable def tree6_4 : Cover.Tree Split :=
  .cert (certificate1483)

/-- The tree of the case [16, 28]. -/
noncomputable def tree6_5 : Cover.Tree Split :=
  .cert (certificate1484)

/-- The tree of the case [16, 29]. -/
noncomputable def tree6_6 : Cover.Tree Split :=
  .cert (certificate1485)

/-- The tree of the case [16, 30]. -/
noncomputable def tree6_7 : Cover.Tree Split :=
  .cert (certificate1486)

/-- The tree of the case [16, 39]. -/
noncomputable def tree6_8 : Cover.Tree Split :=
  .cert (certificate1487)

/-- The tree of the case [16, 41]. -/
noncomputable def tree6_9 : Cover.Tree Split :=
  .cert (certificate1488)

/-- The tree of the case [16, 42]. -/
noncomputable def tree6_10 : Cover.Tree Split :=
  .cert (certificate1489)

/-- The tree of the case [17, 22]. -/
noncomputable def tree6_11 : Cover.Tree Split :=
  .cert (certificate1490)

/-- The tree of the case [17, 23]. -/
noncomputable def tree6_12 : Cover.Tree Split :=
  .cert (certificate1491)

/-- The tree of the case [17, 24]. -/
noncomputable def tree6_13 : Cover.Tree Split :=
  .cert (certificate1492)

/-- The tree of the case [17, 28]. -/
noncomputable def tree6_14 : Cover.Tree Split :=
  .cert (certificate1493)

/-- The tree of the case [17, 29]. -/
noncomputable def tree6_15 : Cover.Tree Split :=
  .cert (certificate1494)

/-- The tree of the case [17, 30]. -/
noncomputable def tree6_16 : Cover.Tree Split :=
  .cert (certificate1495)

/-- The tree of the case [17, 39]. -/
noncomputable def tree6_17 : Cover.Tree Split :=
  .cert (certificate1496)

/-- The tree of the case [17, 41]. -/
noncomputable def tree6_18 : Cover.Tree Split :=
  .cert (certificate1497)

/-- The tree of the case [17, 42]. -/
noncomputable def tree6_19 : Cover.Tree Split :=
  .cert (certificate1498)

/-- The tree of the case [22, 23]. -/
noncomputable def tree6_20 : Cover.Tree Split :=
  .cert (certificate1499)

/-- The tree of the case [22, 24]. -/
noncomputable def tree6_21 : Cover.Tree Split :=
  .cert (certificate1500)

/-- The tree of the case [22, 25]. -/
noncomputable def tree6_22 : Cover.Tree Split :=
  .cert (certificate1501)

/-- The tree of the case [22, 26]. -/
noncomputable def tree6_23 : Cover.Tree Split :=
  .cert (certificate1502)

/-- The tree of the case [22, 27]. -/
noncomputable def tree6_24 : Cover.Tree Split :=
  .cert (certificate1503)

/-- The tree of the case [22, 29]. -/
noncomputable def tree6_25 : Cover.Tree Split :=
  .cert (certificate1504)

/-- The tree of the case [22, 30]. -/
noncomputable def tree6_26 : Cover.Tree Split :=
  .cert (certificate1505)

/-- The cases of chunk 6 with their trees. -/
noncomputable def chunk6 : List (List ℕ × Cover.Tree Split) :=
  [([15, 42], tree6_0),
    ([15, 55], tree6_1),
    ([16, 22], tree6_2),
    ([16, 23], tree6_3),
    ([16, 24], tree6_4),
    ([16, 28], tree6_5),
    ([16, 29], tree6_6),
    ([16, 30], tree6_7),
    ([16, 39], tree6_8),
    ([16, 41], tree6_9),
    ([16, 42], tree6_10),
    ([17, 22], tree6_11),
    ([17, 23], tree6_12),
    ([17, 24], tree6_13),
    ([17, 28], tree6_14),
    ([17, 29], tree6_15),
    ([17, 30], tree6_16),
    ([17, 39], tree6_17),
    ([17, 41], tree6_18),
    ([17, 42], tree6_19),
    ([22, 23], tree6_20),
    ([22, 24], tree6_21),
    ([22, 25], tree6_22),
    ([22, 26], tree6_23),
    ([22, 27], tree6_24),
    ([22, 29], tree6_25),
    ([22, 30], tree6_26)]

theorem chunk6_ok : chunk6.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
