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

/-! # Seven-boundary interior cover, chunk 3

The trees of 23 cases (2464 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [10, 32]. -/
noncomputable def coverTree120 : Cover.Tree Split :=
  .cert (certificate1401)

/-- The tree of the case [10, 33]. -/
noncomputable def coverTree121 : Cover.Tree Split :=
  .cert (certificate1402)

/-- The tree of the case [10, 34]. -/
noncomputable def coverTree122 : Cover.Tree Split :=
  .cert (certificate1403)

/-- The tree of the case [10, 35]. -/
noncomputable def coverTree123 : Cover.Tree Split :=
  .cert (certificate1404)

/-- The tree of the case [10, 36]. -/
noncomputable def coverTree124 : Cover.Tree Split :=
  .cert (certificate1405)

/-- The tree of the case [10, 39]. -/
noncomputable def coverTree125 : Cover.Tree Split :=
  .cert (certificate1406)

/-- The tree of the case [10, 44]. -/
noncomputable def coverTree126 : Cover.Tree Split :=
  .cert (certificate1407)

/-- The tree of the case [10, 45]. -/
noncomputable def coverTree127 : Cover.Tree Split :=
  .cert (certificate1408)

/-- The tree of the case [10, 46]. -/
noncomputable def coverTree128 : Cover.Tree Split :=
  .cert (certificate1409)

/-- The tree of the case [10, 48]. -/
noncomputable def coverTree129 : Cover.Tree Split :=
  .cert (certificate1410)

/-- The tree of the case [10, 49]. -/
noncomputable def coverTree130 : Cover.Tree Split :=
  .cert (certificate1411)

/-- The tree of the case [10, 50]. -/
noncomputable def coverTree131 : Cover.Tree Split :=
  .cert (certificate1412)

/-- The tree of the case [10, 55]. -/
noncomputable def coverTree132 : Cover.Tree Split :=
  .cert (certificate1413)

/-- The tree of the case [11, 13]. -/
noncomputable def coverTree133 : Cover.Tree Split :=
  .cert (certificate1414)

/-- The tree of the case [11, 22]. -/
noncomputable def coverTree134 : Cover.Tree Split :=
  .cert (certificate1415)

/-- The tree of the case [11, 23]. -/
noncomputable def coverTree135 : Cover.Tree Split :=
  .cert (certificate1416)

/-- The tree of the case [11, 24]. -/
noncomputable def coverTree136 : Cover.Tree Split :=
  .cert (certificate1417)

/-- The tree of the case [11, 28]. -/
noncomputable def coverTree137 : Cover.Tree Split :=
  .node (.cut 0 (1 / 2)) [.cert (certificate1418), .cert (certificate1419)]

/-- The tree of the case [11, 29]. -/
noncomputable def coverTree138 : Cover.Tree Split :=
  .cert (certificate1420)

/-- The tree of the case [11, 30]. -/
noncomputable def coverTree139 : Cover.Tree Split :=
  .cert (certificate1421)

/-- The tree of the case [11, 39]. -/
noncomputable def coverTree140 : Cover.Tree Split :=
  .cert (certificate1422)

/-- The tree of the case [11, 41]. -/
noncomputable def coverTree141 : Cover.Tree Split :=
  .cert (certificate1423)

/-- The tree of the case [11, 42]. -/
noncomputable def coverTree142 : Cover.Tree Split :=
  .cert (certificate1424)

/-- The cases of chunk 3 with their trees. -/
noncomputable def chunk3 : List (List ℕ × Cover.Tree Split) :=
  [([10, 32], coverTree120),
    ([10, 33], coverTree121),
    ([10, 34], coverTree122),
    ([10, 35], coverTree123),
    ([10, 36], coverTree124),
    ([10, 39], coverTree125),
    ([10, 44], coverTree126),
    ([10, 45], coverTree127),
    ([10, 46], coverTree128),
    ([10, 48], coverTree129),
    ([10, 49], coverTree130),
    ([10, 50], coverTree131),
    ([10, 55], coverTree132),
    ([11, 13], coverTree133),
    ([11, 22], coverTree134),
    ([11, 23], coverTree135),
    ([11, 24], coverTree136),
    ([11, 28], coverTree137),
    ([11, 29], coverTree138),
    ([11, 30], coverTree139),
    ([11, 39], coverTree140),
    ([11, 41], coverTree141),
    ([11, 42], coverTree142)]

theorem chunk3_ok : chunk3.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
