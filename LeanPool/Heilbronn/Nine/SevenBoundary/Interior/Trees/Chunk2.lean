/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block10

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 2

The trees of 30 cases (2481 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [7, 29]. -/
noncomputable def tree2_0 : Cover.Tree Split :=
  .cert (certificate1370)

/-- The tree of the case [7, 30]. -/
noncomputable def tree2_1 : Cover.Tree Split :=
  .cert (certificate1371)

/-- The tree of the case [7, 39]. -/
noncomputable def tree2_2 : Cover.Tree Split :=
  .cert (certificate1372)

/-- The tree of the case [7, 41]. -/
noncomputable def tree2_3 : Cover.Tree Split :=
  .cert (certificate1373)

/-- The tree of the case [7, 42]. -/
noncomputable def tree2_4 : Cover.Tree Split :=
  .cert (certificate1374)

/-- The tree of the case [7, 55]. -/
noncomputable def tree2_5 : Cover.Tree Split :=
  .cert (certificate1375)

/-- The tree of the case [8, 10]. -/
noncomputable def tree2_6 : Cover.Tree Split :=
  .cert (certificate1376)

/-- The tree of the case [8, 13]. -/
noncomputable def tree2_7 : Cover.Tree Split :=
  .cert (certificate1377)

/-- The tree of the case [8, 22]. -/
noncomputable def tree2_8 : Cover.Tree Split :=
  .cert (certificate1378)

/-- The tree of the case [8, 23]. -/
noncomputable def tree2_9 : Cover.Tree Split :=
  .cert (certificate1379)

/-- The tree of the case [8, 24]. -/
noncomputable def tree2_10 : Cover.Tree Split :=
  .cert (certificate1380)

/-- The tree of the case [8, 28]. -/
noncomputable def tree2_11 : Cover.Tree Split :=
  .cert (certificate1381)

/-- The tree of the case [8, 29]. -/
noncomputable def tree2_12 : Cover.Tree Split :=
  .cert (certificate1382)

/-- The tree of the case [8, 30]. -/
noncomputable def tree2_13 : Cover.Tree Split :=
  .cert (certificate1383)

/-- The tree of the case [8, 39]. -/
noncomputable def tree2_14 : Cover.Tree Split :=
  .cert (certificate1384)

/-- The tree of the case [8, 41]. -/
noncomputable def tree2_15 : Cover.Tree Split :=
  .cert (certificate1385)

/-- The tree of the case [8, 42]. -/
noncomputable def tree2_16 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1386), .cert (certificate1387)]

/-- The tree of the case [8, 55]. -/
noncomputable def tree2_17 : Cover.Tree Split :=
  .cert (certificate1388)

/-- The tree of the case [10, 11]. -/
noncomputable def tree2_18 : Cover.Tree Split :=
  .cert (certificate1389)

/-- The tree of the case [10, 12]. -/
noncomputable def tree2_19 : Cover.Tree Split :=
  .cert (certificate1390)

/-- The tree of the case [10, 14]. -/
noncomputable def tree2_20 : Cover.Tree Split :=
  .cert (certificate1391)

/-- The tree of the case [10, 15]. -/
noncomputable def tree2_21 : Cover.Tree Split :=
  .cert (certificate1392)

/-- The tree of the case [10, 16]. -/
noncomputable def tree2_22 : Cover.Tree Split :=
  .cert (certificate1393)

/-- The tree of the case [10, 17]. -/
noncomputable def tree2_23 : Cover.Tree Split :=
  .cert (certificate1394)

/-- The tree of the case [10, 22]. -/
noncomputable def tree2_24 : Cover.Tree Split :=
  .cert (certificate1395)

/-- The tree of the case [10, 25]. -/
noncomputable def tree2_25 : Cover.Tree Split :=
  .cert (certificate1396)

/-- The tree of the case [10, 26]. -/
noncomputable def tree2_26 : Cover.Tree Split :=
  .cert (certificate1397)

/-- The tree of the case [10, 27]. -/
noncomputable def tree2_27 : Cover.Tree Split :=
  .cert (certificate1398)

/-- The tree of the case [10, 28]. -/
noncomputable def tree2_28 : Cover.Tree Split :=
  .cert (certificate1399)

/-- The tree of the case [10, 31]. -/
noncomputable def tree2_29 : Cover.Tree Split :=
  .cert (certificate1400)

/-- The cases of chunk 2 with their trees. -/
noncomputable def chunk2 : List (List ℕ × Cover.Tree Split) :=
  [([7, 29], tree2_0),
    ([7, 30], tree2_1),
    ([7, 39], tree2_2),
    ([7, 41], tree2_3),
    ([7, 42], tree2_4),
    ([7, 55], tree2_5),
    ([8, 10], tree2_6),
    ([8, 13], tree2_7),
    ([8, 22], tree2_8),
    ([8, 23], tree2_9),
    ([8, 24], tree2_10),
    ([8, 28], tree2_11),
    ([8, 29], tree2_12),
    ([8, 30], tree2_13),
    ([8, 39], tree2_14),
    ([8, 41], tree2_15),
    ([8, 42], tree2_16),
    ([8, 55], tree2_17),
    ([10, 11], tree2_18),
    ([10, 12], tree2_19),
    ([10, 14], tree2_20),
    ([10, 15], tree2_21),
    ([10, 16], tree2_22),
    ([10, 17], tree2_23),
    ([10, 22], tree2_24),
    ([10, 25], tree2_25),
    ([10, 26], tree2_26),
    ([10, 27], tree2_27),
    ([10, 28], tree2_28),
    ([10, 31], tree2_29)]

theorem chunk2_ok : chunk2.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
