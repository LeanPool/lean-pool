/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block11

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 5

The trees of 23 cases (2389 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [13, 46]. -/
noncomputable def tree5_0 : Cover.Tree Split :=
  .cert (certificate1455)

/-- The tree of the case [13, 48]. -/
noncomputable def tree5_1 : Cover.Tree Split :=
  .cert (certificate1456)

/-- The tree of the case [13, 49]. -/
noncomputable def tree5_2 : Cover.Tree Split :=
  .cert (certificate1457)

/-- The tree of the case [13, 50]. -/
noncomputable def tree5_3 : Cover.Tree Split :=
  .cert (certificate1458)

/-- The tree of the case [13, 55]. -/
noncomputable def tree5_4 : Cover.Tree Split :=
  .cert (certificate1459)

/-- The tree of the case [14, 22]. -/
noncomputable def tree5_5 : Cover.Tree Split :=
  .cert (certificate1460)

/-- The tree of the case [14, 23]. -/
noncomputable def tree5_6 : Cover.Tree Split :=
  .cert (certificate1461)

/-- The tree of the case [14, 24]. -/
noncomputable def tree5_7 : Cover.Tree Split :=
  .cert (certificate1462)

/-- The tree of the case [14, 28]. -/
noncomputable def tree5_8 : Cover.Tree Split :=
  .cert (certificate1463)

/-- The tree of the case [14, 29]. -/
noncomputable def tree5_9 : Cover.Tree Split :=
  .cert (certificate1464)

/-- The tree of the case [14, 30]. -/
noncomputable def tree5_10 : Cover.Tree Split :=
  .cert (certificate1465)

/-- The tree of the case [14, 39]. -/
noncomputable def tree5_11 : Cover.Tree Split :=
  .cert (certificate1466)

/-- The tree of the case [14, 41]. -/
noncomputable def tree5_12 : Cover.Tree Split :=
  .cert (certificate1467)

/-- The tree of the case [14, 42]. -/
noncomputable def tree5_13 : Cover.Tree Split :=
  .cert (certificate1468)

/-- The tree of the case [14, 55]. -/
noncomputable def tree5_14 : Cover.Tree Split :=
  .cert (certificate1469)

/-- The tree of the case [15, 22]. -/
noncomputable def tree5_15 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1470), .cert (certificate1471)]

/-- The tree of the case [15, 23]. -/
noncomputable def tree5_16 : Cover.Tree Split :=
  .cert (certificate1472)

/-- The tree of the case [15, 24]. -/
noncomputable def tree5_17 : Cover.Tree Split :=
  .cert (certificate1473)

/-- The tree of the case [15, 28]. -/
noncomputable def tree5_18 : Cover.Tree Split :=
  .cert (certificate1474)

/-- The tree of the case [15, 29]. -/
noncomputable def tree5_19 : Cover.Tree Split :=
  .cert (certificate1475)

/-- The tree of the case [15, 30]. -/
noncomputable def tree5_20 : Cover.Tree Split :=
  .cert (certificate1476)

/-- The tree of the case [15, 39]. -/
noncomputable def tree5_21 : Cover.Tree Split :=
  .cert (certificate1477)

/-- The tree of the case [15, 41]. -/
noncomputable def tree5_22 : Cover.Tree Split :=
  .cert (certificate1478)

/-- The cases of chunk 5 with their trees. -/
noncomputable def chunk5 : List (List ℕ × Cover.Tree Split) :=
  [([13, 46], tree5_0),
    ([13, 48], tree5_1),
    ([13, 49], tree5_2),
    ([13, 50], tree5_3),
    ([13, 55], tree5_4),
    ([14, 22], tree5_5),
    ([14, 23], tree5_6),
    ([14, 24], tree5_7),
    ([14, 28], tree5_8),
    ([14, 29], tree5_9),
    ([14, 30], tree5_10),
    ([14, 39], tree5_11),
    ([14, 41], tree5_12),
    ([14, 42], tree5_13),
    ([14, 55], tree5_14),
    ([15, 22], tree5_15),
    ([15, 23], tree5_16),
    ([15, 24], tree5_17),
    ([15, 28], tree5_18),
    ([15, 29], tree5_19),
    ([15, 30], tree5_20),
    ([15, 39], tree5_21),
    ([15, 41], tree5_22)]

theorem chunk5_ok : chunk5.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
