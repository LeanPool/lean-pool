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

/-! # Seven-boundary interior cover, chunk 1

The trees of 28 cases (2452 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [6, 15]. -/
noncomputable def coverTree45 : Cover.Tree Split :=
  .cert (certificate1341)

/-- The tree of the case [6, 16]. -/
noncomputable def coverTree48 : Cover.Tree Split :=
  .cert (certificate1342)

/-- The tree of the case [6, 17]. -/
noncomputable def coverTree50 : Cover.Tree Split :=
  .cert (certificate1343)

/-- The tree of the case [6, 22]. -/
noncomputable def coverTree51 : Cover.Tree Split :=
  .cert (certificate1344)

/-- The tree of the case [6, 25]. -/
noncomputable def coverTree52 : Cover.Tree Split :=
  .cert (certificate1345)

/-- The tree of the case [6, 26]. -/
noncomputable def coverTree53 : Cover.Tree Split :=
  .cert (certificate1346)

/-- The tree of the case [6, 27]. -/
noncomputable def coverTree54 : Cover.Tree Split :=
  .cert (certificate1347)

/-- The tree of the case [6, 28]. -/
noncomputable def coverTree55 : Cover.Tree Split :=
  .cert (certificate1348)

/-- The tree of the case [6, 31]. -/
noncomputable def coverTree56 : Cover.Tree Split :=
  .cert (certificate1349)

/-- The tree of the case [6, 32]. -/
noncomputable def coverTree57 : Cover.Tree Split :=
  .cert (certificate1350)

/-- The tree of the case [6, 33]. -/
noncomputable def coverTree58 : Cover.Tree Split :=
  .cert (certificate1351)

/-- The tree of the case [6, 34]. -/
noncomputable def coverTree59 : Cover.Tree Split :=
  .cert (certificate1352)

/-- The tree of the case [6, 35]. -/
noncomputable def coverTree60 : Cover.Tree Split :=
  .cert (certificate1353)

/-- The tree of the case [6, 36]. -/
noncomputable def coverTree61 : Cover.Tree Split :=
  .cert (certificate1354)

/-- The tree of the case [6, 39]. -/
noncomputable def coverTree62 : Cover.Tree Split :=
  .cert (certificate1355)

/-- The tree of the case [6, 44]. -/
noncomputable def coverTree63 : Cover.Tree Split :=
  .cert (certificate1356)

/-- The tree of the case [6, 45]. -/
noncomputable def coverTree64 : Cover.Tree Split :=
  .cert (certificate1357)

/-- The tree of the case [6, 46]. -/
noncomputable def coverTree65 : Cover.Tree Split :=
  .node (.cut 4 (1 / 2)) [.cert (certificate1358), .cert (certificate1359)]

/-- The tree of the case [6, 48]. -/
noncomputable def coverTree66 : Cover.Tree Split :=
  .cert (certificate1360)

/-- The tree of the case [6, 49]. -/
noncomputable def coverTree67 : Cover.Tree Split :=
  .cert (certificate1361)

/-- The tree of the case [6, 50]. -/
noncomputable def coverTree68 : Cover.Tree Split :=
  .cert (certificate1362)

/-- The tree of the case [6, 55]. -/
noncomputable def coverTree69 : Cover.Tree Split :=
  .cert (certificate1363)

/-- The tree of the case [7, 10]. -/
noncomputable def coverTree70 : Cover.Tree Split :=
  .cert (certificate1364)

/-- The tree of the case [7, 13]. -/
noncomputable def coverTree71 : Cover.Tree Split :=
  .cert (certificate1365)

/-- The tree of the case [7, 22]. -/
noncomputable def coverTree72 : Cover.Tree Split :=
  .cert (certificate1366)

/-- The tree of the case [7, 23]. -/
noncomputable def coverTree73 : Cover.Tree Split :=
  .cert (certificate1367)

/-- The tree of the case [7, 24]. -/
noncomputable def coverTree74 : Cover.Tree Split :=
  .cert (certificate1368)

/-- The tree of the case [7, 28]. -/
noncomputable def coverTree75 : Cover.Tree Split :=
  .cert (certificate1369)

/-- The cases of chunk 1 with their trees. -/
noncomputable def chunk1 : List (List ℕ × Cover.Tree Split) :=
  [([6, 15], coverTree45),
    ([6, 16], coverTree48),
    ([6, 17], coverTree50),
    ([6, 22], coverTree51),
    ([6, 25], coverTree52),
    ([6, 26], coverTree53),
    ([6, 27], coverTree54),
    ([6, 28], coverTree55),
    ([6, 31], coverTree56),
    ([6, 32], coverTree57),
    ([6, 33], coverTree58),
    ([6, 34], coverTree59),
    ([6, 35], coverTree60),
    ([6, 36], coverTree61),
    ([6, 39], coverTree62),
    ([6, 44], coverTree63),
    ([6, 45], coverTree64),
    ([6, 46], coverTree65),
    ([6, 48], coverTree66),
    ([6, 49], coverTree67),
    ([6, 50], coverTree68),
    ([6, 55], coverTree69),
    ([7, 10], coverTree70),
    ([7, 13], coverTree71),
    ([7, 22], coverTree72),
    ([7, 23], coverTree73),
    ([7, 24], coverTree74),
    ([7, 28], coverTree75)]

theorem chunk1_ok : chunk1.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
