/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree150 : Cover.Tree Split :=
  .cert (certificate1425)

/-- The tree of the case [12, 13]. -/
noncomputable def coverTree151 : Cover.Tree Split :=
  .cert (certificate1426)

/-- The tree of the case [12, 22]. -/
noncomputable def coverTree152 : Cover.Tree Split :=
  .cert (certificate1427)

/-- The tree of the case [12, 23]. -/
noncomputable def coverTree153 : Cover.Tree Split :=
  .cert (certificate1428)

/-- The tree of the case [12, 24]. -/
noncomputable def coverTree154 : Cover.Tree Split :=
  .cert (certificate1429)

/-- The tree of the case [12, 28]. -/
noncomputable def coverTree155 : Cover.Tree Split :=
  .cert (certificate1430)

/-- The tree of the case [12, 29]. -/
noncomputable def coverTree156 : Cover.Tree Split :=
  .cert (certificate1431)

/-- The tree of the case [12, 30]. -/
noncomputable def coverTree157 : Cover.Tree Split :=
  .cert (certificate1432)

/-- The tree of the case [12, 39]. -/
noncomputable def coverTree158 : Cover.Tree Split :=
  .cert (certificate1433)

/-- The tree of the case [12, 41]. -/
noncomputable def coverTree159 : Cover.Tree Split :=
  .cert (certificate1434)

/-- The tree of the case [12, 42]. -/
noncomputable def coverTree160 : Cover.Tree Split :=
  .cert (certificate1435)

/-- The tree of the case [12, 55]. -/
noncomputable def coverTree161 : Cover.Tree Split :=
  .cert (certificate1436)

/-- The tree of the case [13, 14]. -/
noncomputable def coverTree162 : Cover.Tree Split :=
  .cert (certificate1437)

/-- The tree of the case [13, 15]. -/
noncomputable def coverTree163 : Cover.Tree Split :=
  .cert (certificate1438)

/-- The tree of the case [13, 16]. -/
noncomputable def coverTree164 : Cover.Tree Split :=
  .cert (certificate1439)

/-- The tree of the case [13, 17]. -/
noncomputable def coverTree165 : Cover.Tree Split :=
  .cert (certificate1440)

/-- The tree of the case [13, 22]. -/
noncomputable def coverTree166 : Cover.Tree Split :=
  .cert (certificate1441)

/-- The tree of the case [13, 25]. -/
noncomputable def coverTree167 : Cover.Tree Split :=
  .cert (certificate1442)

/-- The tree of the case [13, 26]. -/
noncomputable def coverTree168 : Cover.Tree Split :=
  .cert (certificate1443)

/-- The tree of the case [13, 27]. -/
noncomputable def coverTree169 : Cover.Tree Split :=
  .cert (certificate1444)

/-- The tree of the case [13, 28]. -/
noncomputable def coverTree170 : Cover.Tree Split :=
  .cert (certificate1445)

/-- The tree of the case [13, 31]. -/
noncomputable def coverTree171 : Cover.Tree Split :=
  .cert (certificate1446)

/-- The tree of the case [13, 32]. -/
noncomputable def coverTree172 : Cover.Tree Split :=
  .cert (certificate1447)

/-- The tree of the case [13, 33]. -/
noncomputable def coverTree173 : Cover.Tree Split :=
  .cert (certificate1448)

/-- The tree of the case [13, 34]. -/
noncomputable def coverTree174 : Cover.Tree Split :=
  .cert (certificate1449)

/-- The tree of the case [13, 35]. -/
noncomputable def coverTree175 : Cover.Tree Split :=
  .cert (certificate1450)

/-- The tree of the case [13, 36]. -/
noncomputable def coverTree176 : Cover.Tree Split :=
  .cert (certificate1451)

/-- The tree of the case [13, 39]. -/
noncomputable def coverTree177 : Cover.Tree Split :=
  .cert (certificate1452)

/-- The tree of the case [13, 44]. -/
noncomputable def coverTree178 : Cover.Tree Split :=
  .cert (certificate1453)

/-- The tree of the case [13, 45]. -/
noncomputable def coverTree179 : Cover.Tree Split :=
  .cert (certificate1454)

/-- The cases of chunk 4 with their trees. -/
noncomputable def chunk4 : List (List ℕ × Cover.Tree Split) :=
  [([11, 55], coverTree150),
    ([12, 13], coverTree151),
    ([12, 22], coverTree152),
    ([12, 23], coverTree153),
    ([12, 24], coverTree154),
    ([12, 28], coverTree155),
    ([12, 29], coverTree156),
    ([12, 30], coverTree157),
    ([12, 39], coverTree158),
    ([12, 41], coverTree159),
    ([12, 42], coverTree160),
    ([12, 55], coverTree161),
    ([13, 14], coverTree162),
    ([13, 15], coverTree163),
    ([13, 16], coverTree164),
    ([13, 17], coverTree165),
    ([13, 22], coverTree166),
    ([13, 25], coverTree167),
    ([13, 26], coverTree168),
    ([13, 27], coverTree169),
    ([13, 28], coverTree170),
    ([13, 31], coverTree171),
    ([13, 32], coverTree172),
    ([13, 33], coverTree173),
    ([13, 34], coverTree174),
    ([13, 35], coverTree175),
    ([13, 36], coverTree176),
    ([13, 39], coverTree177),
    ([13, 44], coverTree178),
    ([13, 45], coverTree179)]

theorem chunk4_ok : chunk4.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
