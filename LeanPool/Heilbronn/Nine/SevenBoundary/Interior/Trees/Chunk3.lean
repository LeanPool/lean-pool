/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block10

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 3

The trees of 23 cases (2464 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [10, 32]. -/
noncomputable def tree3_0 : Cover.Tree Split :=
  .cert (certificate1401)

/-- The tree of the case [10, 33]. -/
noncomputable def tree3_1 : Cover.Tree Split :=
  .cert (certificate1402)

/-- The tree of the case [10, 34]. -/
noncomputable def tree3_2 : Cover.Tree Split :=
  .cert (certificate1403)

/-- The tree of the case [10, 35]. -/
noncomputable def tree3_3 : Cover.Tree Split :=
  .cert (certificate1404)

/-- The tree of the case [10, 36]. -/
noncomputable def tree3_4 : Cover.Tree Split :=
  .cert (certificate1405)

/-- The tree of the case [10, 39]. -/
noncomputable def tree3_5 : Cover.Tree Split :=
  .cert (certificate1406)

/-- The tree of the case [10, 44]. -/
noncomputable def tree3_6 : Cover.Tree Split :=
  .cert (certificate1407)

/-- The tree of the case [10, 45]. -/
noncomputable def tree3_7 : Cover.Tree Split :=
  .cert (certificate1408)

/-- The tree of the case [10, 46]. -/
noncomputable def tree3_8 : Cover.Tree Split :=
  .cert (certificate1409)

/-- The tree of the case [10, 48]. -/
noncomputable def tree3_9 : Cover.Tree Split :=
  .cert (certificate1410)

/-- The tree of the case [10, 49]. -/
noncomputable def tree3_10 : Cover.Tree Split :=
  .cert (certificate1411)

/-- The tree of the case [10, 50]. -/
noncomputable def tree3_11 : Cover.Tree Split :=
  .cert (certificate1412)

/-- The tree of the case [10, 55]. -/
noncomputable def tree3_12 : Cover.Tree Split :=
  .cert (certificate1413)

/-- The tree of the case [11, 13]. -/
noncomputable def tree3_13 : Cover.Tree Split :=
  .cert (certificate1414)

/-- The tree of the case [11, 22]. -/
noncomputable def tree3_14 : Cover.Tree Split :=
  .cert (certificate1415)

/-- The tree of the case [11, 23]. -/
noncomputable def tree3_15 : Cover.Tree Split :=
  .cert (certificate1416)

/-- The tree of the case [11, 24]. -/
noncomputable def tree3_16 : Cover.Tree Split :=
  .cert (certificate1417)

/-- The tree of the case [11, 28]. -/
noncomputable def tree3_17 : Cover.Tree Split :=
  .node (.cut 0 (1 / 2)) [.cert (certificate1418), .cert (certificate1419)]

/-- The tree of the case [11, 29]. -/
noncomputable def tree3_18 : Cover.Tree Split :=
  .cert (certificate1420)

/-- The tree of the case [11, 30]. -/
noncomputable def tree3_19 : Cover.Tree Split :=
  .cert (certificate1421)

/-- The tree of the case [11, 39]. -/
noncomputable def tree3_20 : Cover.Tree Split :=
  .cert (certificate1422)

/-- The tree of the case [11, 41]. -/
noncomputable def tree3_21 : Cover.Tree Split :=
  .cert (certificate1423)

/-- The tree of the case [11, 42]. -/
noncomputable def tree3_22 : Cover.Tree Split :=
  .cert (certificate1424)

/-- The cases of chunk 3 with their trees. -/
noncomputable def chunk3 : List (List ℕ × Cover.Tree Split) :=
  [([10, 32], tree3_0),
    ([10, 33], tree3_1),
    ([10, 34], tree3_2),
    ([10, 35], tree3_3),
    ([10, 36], tree3_4),
    ([10, 39], tree3_5),
    ([10, 44], tree3_6),
    ([10, 45], tree3_7),
    ([10, 46], tree3_8),
    ([10, 48], tree3_9),
    ([10, 49], tree3_10),
    ([10, 50], tree3_11),
    ([10, 55], tree3_12),
    ([11, 13], tree3_13),
    ([11, 22], tree3_14),
    ([11, 23], tree3_15),
    ([11, 24], tree3_16),
    ([11, 28], tree3_17),
    ([11, 29], tree3_18),
    ([11, 30], tree3_19),
    ([11, 39], tree3_20),
    ([11, 41], tree3_21),
    ([11, 42], tree3_22)]

theorem chunk3_ok : chunk3.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
