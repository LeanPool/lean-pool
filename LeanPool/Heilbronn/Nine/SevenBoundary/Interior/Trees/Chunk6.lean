/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree217 : Cover.Tree Split :=
  .cert (certificate1479)

/-- The tree of the case [15, 55]. -/
noncomputable def coverTree218 : Cover.Tree Split :=
  .cert (certificate1480)

/-- The tree of the case [16, 22]. -/
noncomputable def coverTree219 : Cover.Tree Split :=
  .cert (certificate1481)

/-- The tree of the case [16, 23]. -/
noncomputable def coverTree220 : Cover.Tree Split :=
  .cert (certificate1482)

/-- The tree of the case [16, 24]. -/
noncomputable def coverTree221 : Cover.Tree Split :=
  .cert (certificate1483)

/-- The tree of the case [16, 28]. -/
noncomputable def coverTree222 : Cover.Tree Split :=
  .cert (certificate1484)

/-- The tree of the case [16, 29]. -/
noncomputable def coverTree223 : Cover.Tree Split :=
  .cert (certificate1485)

/-- The tree of the case [16, 30]. -/
noncomputable def coverTree224 : Cover.Tree Split :=
  .cert (certificate1486)

/-- The tree of the case [16, 39]. -/
noncomputable def coverTree225 : Cover.Tree Split :=
  .cert (certificate1487)

/-- The tree of the case [16, 41]. -/
noncomputable def coverTree226 : Cover.Tree Split :=
  .cert (certificate1488)

/-- The tree of the case [16, 42]. -/
noncomputable def coverTree227 : Cover.Tree Split :=
  .cert (certificate1489)

/-- The tree of the case [17, 22]. -/
noncomputable def coverTree228 : Cover.Tree Split :=
  .cert (certificate1490)

/-- The tree of the case [17, 23]. -/
noncomputable def coverTree229 : Cover.Tree Split :=
  .cert (certificate1491)

/-- The tree of the case [17, 24]. -/
noncomputable def coverTree230 : Cover.Tree Split :=
  .cert (certificate1492)

/-- The tree of the case [17, 28]. -/
noncomputable def coverTree231 : Cover.Tree Split :=
  .cert (certificate1493)

/-- The tree of the case [17, 29]. -/
noncomputable def coverTree232 : Cover.Tree Split :=
  .cert (certificate1494)

/-- The tree of the case [17, 30]. -/
noncomputable def coverTree233 : Cover.Tree Split :=
  .cert (certificate1495)

/-- The tree of the case [17, 39]. -/
noncomputable def coverTree234 : Cover.Tree Split :=
  .cert (certificate1496)

/-- The tree of the case [17, 41]. -/
noncomputable def coverTree235 : Cover.Tree Split :=
  .cert (certificate1497)

/-- The tree of the case [17, 42]. -/
noncomputable def coverTree236 : Cover.Tree Split :=
  .cert (certificate1498)

/-- The tree of the case [22, 23]. -/
noncomputable def coverTree237 : Cover.Tree Split :=
  .cert (certificate1499)

/-- The tree of the case [22, 24]. -/
noncomputable def coverTree238 : Cover.Tree Split :=
  .cert (certificate1500)

/-- The tree of the case [22, 25]. -/
noncomputable def coverTree239 : Cover.Tree Split :=
  .cert (certificate1501)

/-- The tree of the case [22, 26]. -/
noncomputable def coverTree240 : Cover.Tree Split :=
  .cert (certificate1502)

/-- The tree of the case [22, 27]. -/
noncomputable def coverTree241 : Cover.Tree Split :=
  .cert (certificate1503)

/-- The tree of the case [22, 29]. -/
noncomputable def coverTree242 : Cover.Tree Split :=
  .cert (certificate1504)

/-- The tree of the case [22, 30]. -/
noncomputable def coverTree243 : Cover.Tree Split :=
  .cert (certificate1505)

/-- The cases of chunk 6 with their trees. -/
noncomputable def chunk6 : List (List ℕ × Cover.Tree Split) :=
  [([15, 42], coverTree217),
    ([15, 55], coverTree218),
    ([16, 22], coverTree219),
    ([16, 23], coverTree220),
    ([16, 24], coverTree221),
    ([16, 28], coverTree222),
    ([16, 29], coverTree223),
    ([16, 30], coverTree224),
    ([16, 39], coverTree225),
    ([16, 41], coverTree226),
    ([16, 42], coverTree227),
    ([17, 22], coverTree228),
    ([17, 23], coverTree229),
    ([17, 24], coverTree230),
    ([17, 28], coverTree231),
    ([17, 29], coverTree232),
    ([17, 30], coverTree233),
    ([17, 39], coverTree234),
    ([17, 41], coverTree235),
    ([17, 42], coverTree236),
    ([22, 23], coverTree237),
    ([22, 24], coverTree238),
    ([22, 25], coverTree239),
    ([22, 26], coverTree240),
    ([22, 27], coverTree241),
    ([22, 29], coverTree242),
    ([22, 30], coverTree243)]

theorem chunk6_ok : chunk6.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
