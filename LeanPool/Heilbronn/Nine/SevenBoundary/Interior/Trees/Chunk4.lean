/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block10
public import LeanPool.Heilbronn.Nine.CertificateData.Block11

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 4

The trees of 30 cases (2438 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [11, 55]. -/
noncomputable def tree4_0 : Cover.Tree Split :=
  .cert (certificate1425)

/-- The tree of the case [12, 13]. -/
noncomputable def tree4_1 : Cover.Tree Split :=
  .cert (certificate1426)

/-- The tree of the case [12, 22]. -/
noncomputable def tree4_2 : Cover.Tree Split :=
  .cert (certificate1427)

/-- The tree of the case [12, 23]. -/
noncomputable def tree4_3 : Cover.Tree Split :=
  .cert (certificate1428)

/-- The tree of the case [12, 24]. -/
noncomputable def tree4_4 : Cover.Tree Split :=
  .cert (certificate1429)

/-- The tree of the case [12, 28]. -/
noncomputable def tree4_5 : Cover.Tree Split :=
  .cert (certificate1430)

/-- The tree of the case [12, 29]. -/
noncomputable def tree4_6 : Cover.Tree Split :=
  .cert (certificate1431)

/-- The tree of the case [12, 30]. -/
noncomputable def tree4_7 : Cover.Tree Split :=
  .cert (certificate1432)

/-- The tree of the case [12, 39]. -/
noncomputable def tree4_8 : Cover.Tree Split :=
  .cert (certificate1433)

/-- The tree of the case [12, 41]. -/
noncomputable def tree4_9 : Cover.Tree Split :=
  .cert (certificate1434)

/-- The tree of the case [12, 42]. -/
noncomputable def tree4_10 : Cover.Tree Split :=
  .cert (certificate1435)

/-- The tree of the case [12, 55]. -/
noncomputable def tree4_11 : Cover.Tree Split :=
  .cert (certificate1436)

/-- The tree of the case [13, 14]. -/
noncomputable def tree4_12 : Cover.Tree Split :=
  .cert (certificate1437)

/-- The tree of the case [13, 15]. -/
noncomputable def tree4_13 : Cover.Tree Split :=
  .cert (certificate1438)

/-- The tree of the case [13, 16]. -/
noncomputable def tree4_14 : Cover.Tree Split :=
  .cert (certificate1439)

/-- The tree of the case [13, 17]. -/
noncomputable def tree4_15 : Cover.Tree Split :=
  .cert (certificate1440)

/-- The tree of the case [13, 22]. -/
noncomputable def tree4_16 : Cover.Tree Split :=
  .cert (certificate1441)

/-- The tree of the case [13, 25]. -/
noncomputable def tree4_17 : Cover.Tree Split :=
  .cert (certificate1442)

/-- The tree of the case [13, 26]. -/
noncomputable def tree4_18 : Cover.Tree Split :=
  .cert (certificate1443)

/-- The tree of the case [13, 27]. -/
noncomputable def tree4_19 : Cover.Tree Split :=
  .cert (certificate1444)

/-- The tree of the case [13, 28]. -/
noncomputable def tree4_20 : Cover.Tree Split :=
  .cert (certificate1445)

/-- The tree of the case [13, 31]. -/
noncomputable def tree4_21 : Cover.Tree Split :=
  .cert (certificate1446)

/-- The tree of the case [13, 32]. -/
noncomputable def tree4_22 : Cover.Tree Split :=
  .cert (certificate1447)

/-- The tree of the case [13, 33]. -/
noncomputable def tree4_23 : Cover.Tree Split :=
  .cert (certificate1448)

/-- The tree of the case [13, 34]. -/
noncomputable def tree4_24 : Cover.Tree Split :=
  .cert (certificate1449)

/-- The tree of the case [13, 35]. -/
noncomputable def tree4_25 : Cover.Tree Split :=
  .cert (certificate1450)

/-- The tree of the case [13, 36]. -/
noncomputable def tree4_26 : Cover.Tree Split :=
  .cert (certificate1451)

/-- The tree of the case [13, 39]. -/
noncomputable def tree4_27 : Cover.Tree Split :=
  .cert (certificate1452)

/-- The tree of the case [13, 44]. -/
noncomputable def tree4_28 : Cover.Tree Split :=
  .cert (certificate1453)

/-- The tree of the case [13, 45]. -/
noncomputable def tree4_29 : Cover.Tree Split :=
  .cert (certificate1454)

/-- The cases of chunk 4 with their trees. -/
noncomputable def chunk4 : List (List ℕ × Cover.Tree Split) :=
  [([11, 55], tree4_0),
    ([12, 13], tree4_1),
    ([12, 22], tree4_2),
    ([12, 23], tree4_3),
    ([12, 24], tree4_4),
    ([12, 28], tree4_5),
    ([12, 29], tree4_6),
    ([12, 30], tree4_7),
    ([12, 39], tree4_8),
    ([12, 41], tree4_9),
    ([12, 42], tree4_10),
    ([12, 55], tree4_11),
    ([13, 14], tree4_12),
    ([13, 15], tree4_13),
    ([13, 16], tree4_14),
    ([13, 17], tree4_15),
    ([13, 22], tree4_16),
    ([13, 25], tree4_17),
    ([13, 26], tree4_18),
    ([13, 27], tree4_19),
    ([13, 28], tree4_20),
    ([13, 31], tree4_21),
    ([13, 32], tree4_22),
    ([13, 33], tree4_23),
    ([13, 34], tree4_24),
    ([13, 35], tree4_25),
    ([13, 36], tree4_26),
    ([13, 39], tree4_27),
    ([13, 44], tree4_28),
    ([13, 45], tree4_29)]

theorem chunk4_ok : chunk4.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
