/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree88 : Cover.Tree Split :=
  .cert (certificate1370)

/-- The tree of the case [7, 30]. -/
noncomputable def coverTree89 : Cover.Tree Split :=
  .cert (certificate1371)

/-- The tree of the case [7, 39]. -/
noncomputable def coverTree90 : Cover.Tree Split :=
  .cert (certificate1372)

/-- The tree of the case [7, 41]. -/
noncomputable def coverTree91 : Cover.Tree Split :=
  .cert (certificate1373)

/-- The tree of the case [7, 42]. -/
noncomputable def coverTree92 : Cover.Tree Split :=
  .cert (certificate1374)

/-- The tree of the case [7, 55]. -/
noncomputable def coverTree93 : Cover.Tree Split :=
  .cert (certificate1375)

/-- The tree of the case [8, 10]. -/
noncomputable def coverTree94 : Cover.Tree Split :=
  .cert (certificate1376)

/-- The tree of the case [8, 13]. -/
noncomputable def coverTree95 : Cover.Tree Split :=
  .cert (certificate1377)

/-- The tree of the case [8, 22]. -/
noncomputable def coverTree96 : Cover.Tree Split :=
  .cert (certificate1378)

/-- The tree of the case [8, 23]. -/
noncomputable def coverTree97 : Cover.Tree Split :=
  .cert (certificate1379)

/-- The tree of the case [8, 24]. -/
noncomputable def coverTree98 : Cover.Tree Split :=
  .cert (certificate1380)

/-- The tree of the case [8, 28]. -/
noncomputable def coverTree99 : Cover.Tree Split :=
  .cert (certificate1381)

/-- The tree of the case [8, 29]. -/
noncomputable def coverTree100 : Cover.Tree Split :=
  .cert (certificate1382)

/-- The tree of the case [8, 30]. -/
noncomputable def coverTree101 : Cover.Tree Split :=
  .cert (certificate1383)

/-- The tree of the case [8, 39]. -/
noncomputable def coverTree102 : Cover.Tree Split :=
  .cert (certificate1384)

/-- The tree of the case [8, 41]. -/
noncomputable def coverTree103 : Cover.Tree Split :=
  .cert (certificate1385)

/-- The tree of the case [8, 42]. -/
noncomputable def coverTree104 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1386), .cert (certificate1387)]

/-- The tree of the case [8, 55]. -/
noncomputable def coverTree105 : Cover.Tree Split :=
  .cert (certificate1388)

/-- The tree of the case [10, 11]. -/
noncomputable def coverTree106 : Cover.Tree Split :=
  .cert (certificate1389)

/-- The tree of the case [10, 12]. -/
noncomputable def coverTree107 : Cover.Tree Split :=
  .cert (certificate1390)

/-- The tree of the case [10, 14]. -/
noncomputable def coverTree108 : Cover.Tree Split :=
  .cert (certificate1391)

/-- The tree of the case [10, 15]. -/
noncomputable def coverTree109 : Cover.Tree Split :=
  .cert (certificate1392)

/-- The tree of the case [10, 16]. -/
noncomputable def coverTree110 : Cover.Tree Split :=
  .cert (certificate1393)

/-- The tree of the case [10, 17]. -/
noncomputable def coverTree111 : Cover.Tree Split :=
  .cert (certificate1394)

/-- The tree of the case [10, 22]. -/
noncomputable def coverTree112 : Cover.Tree Split :=
  .cert (certificate1395)

/-- The tree of the case [10, 25]. -/
noncomputable def coverTree113 : Cover.Tree Split :=
  .cert (certificate1396)

/-- The tree of the case [10, 26]. -/
noncomputable def coverTree114 : Cover.Tree Split :=
  .cert (certificate1397)

/-- The tree of the case [10, 27]. -/
noncomputable def coverTree115 : Cover.Tree Split :=
  .cert (certificate1398)

/-- The tree of the case [10, 28]. -/
noncomputable def coverTree116 : Cover.Tree Split :=
  .cert (certificate1399)

/-- The tree of the case [10, 31]. -/
noncomputable def coverTree117 : Cover.Tree Split :=
  .cert (certificate1400)

/-- The cases of chunk 2 with their trees. -/
noncomputable def chunk2 : List (List ℕ × Cover.Tree Split) :=
  [([7, 29], coverTree88),
    ([7, 30], coverTree89),
    ([7, 39], coverTree90),
    ([7, 41], coverTree91),
    ([7, 42], coverTree92),
    ([7, 55], coverTree93),
    ([8, 10], coverTree94),
    ([8, 13], coverTree95),
    ([8, 22], coverTree96),
    ([8, 23], coverTree97),
    ([8, 24], coverTree98),
    ([8, 28], coverTree99),
    ([8, 29], coverTree100),
    ([8, 30], coverTree101),
    ([8, 39], coverTree102),
    ([8, 41], coverTree103),
    ([8, 42], coverTree104),
    ([8, 55], coverTree105),
    ([10, 11], coverTree106),
    ([10, 12], coverTree107),
    ([10, 14], coverTree108),
    ([10, 15], coverTree109),
    ([10, 16], coverTree110),
    ([10, 17], coverTree111),
    ([10, 22], coverTree112),
    ([10, 25], coverTree113),
    ([10, 26], coverTree114),
    ([10, 27], coverTree115),
    ([10, 28], coverTree116),
    ([10, 31], coverTree117)]

theorem chunk2_ok : chunk2.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
