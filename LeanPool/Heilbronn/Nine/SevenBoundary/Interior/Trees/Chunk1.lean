/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block10

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 1

The trees of 28 cases (2452 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [6, 15]. -/
noncomputable def tree1_0 : Cover.Tree Split :=
  .cert (certificate1341)

/-- The tree of the case [6, 16]. -/
noncomputable def tree1_1 : Cover.Tree Split :=
  .cert (certificate1342)

/-- The tree of the case [6, 17]. -/
noncomputable def tree1_2 : Cover.Tree Split :=
  .cert (certificate1343)

/-- The tree of the case [6, 22]. -/
noncomputable def tree1_3 : Cover.Tree Split :=
  .cert (certificate1344)

/-- The tree of the case [6, 25]. -/
noncomputable def tree1_4 : Cover.Tree Split :=
  .cert (certificate1345)

/-- The tree of the case [6, 26]. -/
noncomputable def tree1_5 : Cover.Tree Split :=
  .cert (certificate1346)

/-- The tree of the case [6, 27]. -/
noncomputable def tree1_6 : Cover.Tree Split :=
  .cert (certificate1347)

/-- The tree of the case [6, 28]. -/
noncomputable def tree1_7 : Cover.Tree Split :=
  .cert (certificate1348)

/-- The tree of the case [6, 31]. -/
noncomputable def tree1_8 : Cover.Tree Split :=
  .cert (certificate1349)

/-- The tree of the case [6, 32]. -/
noncomputable def tree1_9 : Cover.Tree Split :=
  .cert (certificate1350)

/-- The tree of the case [6, 33]. -/
noncomputable def tree1_10 : Cover.Tree Split :=
  .cert (certificate1351)

/-- The tree of the case [6, 34]. -/
noncomputable def tree1_11 : Cover.Tree Split :=
  .cert (certificate1352)

/-- The tree of the case [6, 35]. -/
noncomputable def tree1_12 : Cover.Tree Split :=
  .cert (certificate1353)

/-- The tree of the case [6, 36]. -/
noncomputable def tree1_13 : Cover.Tree Split :=
  .cert (certificate1354)

/-- The tree of the case [6, 39]. -/
noncomputable def tree1_14 : Cover.Tree Split :=
  .cert (certificate1355)

/-- The tree of the case [6, 44]. -/
noncomputable def tree1_15 : Cover.Tree Split :=
  .cert (certificate1356)

/-- The tree of the case [6, 45]. -/
noncomputable def tree1_16 : Cover.Tree Split :=
  .cert (certificate1357)

/-- The tree of the case [6, 46]. -/
noncomputable def tree1_17 : Cover.Tree Split :=
  .node (.cut 4 (1 / 2)) [.cert (certificate1358), .cert (certificate1359)]

/-- The tree of the case [6, 48]. -/
noncomputable def tree1_18 : Cover.Tree Split :=
  .cert (certificate1360)

/-- The tree of the case [6, 49]. -/
noncomputable def tree1_19 : Cover.Tree Split :=
  .cert (certificate1361)

/-- The tree of the case [6, 50]. -/
noncomputable def tree1_20 : Cover.Tree Split :=
  .cert (certificate1362)

/-- The tree of the case [6, 55]. -/
noncomputable def tree1_21 : Cover.Tree Split :=
  .cert (certificate1363)

/-- The tree of the case [7, 10]. -/
noncomputable def tree1_22 : Cover.Tree Split :=
  .cert (certificate1364)

/-- The tree of the case [7, 13]. -/
noncomputable def tree1_23 : Cover.Tree Split :=
  .cert (certificate1365)

/-- The tree of the case [7, 22]. -/
noncomputable def tree1_24 : Cover.Tree Split :=
  .cert (certificate1366)

/-- The tree of the case [7, 23]. -/
noncomputable def tree1_25 : Cover.Tree Split :=
  .cert (certificate1367)

/-- The tree of the case [7, 24]. -/
noncomputable def tree1_26 : Cover.Tree Split :=
  .cert (certificate1368)

/-- The tree of the case [7, 28]. -/
noncomputable def tree1_27 : Cover.Tree Split :=
  .cert (certificate1369)

/-- The cases of chunk 1 with their trees. -/
noncomputable def chunk1 : List (List ℕ × Cover.Tree Split) :=
  [([6, 15], tree1_0),
    ([6, 16], tree1_1),
    ([6, 17], tree1_2),
    ([6, 22], tree1_3),
    ([6, 25], tree1_4),
    ([6, 26], tree1_5),
    ([6, 27], tree1_6),
    ([6, 28], tree1_7),
    ([6, 31], tree1_8),
    ([6, 32], tree1_9),
    ([6, 33], tree1_10),
    ([6, 34], tree1_11),
    ([6, 35], tree1_12),
    ([6, 36], tree1_13),
    ([6, 39], tree1_14),
    ([6, 44], tree1_15),
    ([6, 45], tree1_16),
    ([6, 46], tree1_17),
    ([6, 48], tree1_18),
    ([6, 49], tree1_19),
    ([6, 50], tree1_20),
    ([6, 55], tree1_21),
    ([7, 10], tree1_22),
    ([7, 13], tree1_23),
    ([7, 22], tree1_24),
    ([7, 23], tree1_25),
    ([7, 24], tree1_26),
    ([7, 28], tree1_27)]

theorem chunk1_ok : chunk1.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
