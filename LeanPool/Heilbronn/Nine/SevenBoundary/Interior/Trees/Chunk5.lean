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

/-! # Seven-boundary interior cover, chunk 5

The trees of 23 cases (2389 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [13, 46]. -/
noncomputable def coverTree182 : Cover.Tree Split :=
  .cert (certificate1455)

/-- The tree of the case [13, 48]. -/
noncomputable def coverTree183 : Cover.Tree Split :=
  .cert (certificate1456)

/-- The tree of the case [13, 49]. -/
noncomputable def coverTree184 : Cover.Tree Split :=
  .cert (certificate1457)

/-- The tree of the case [13, 50]. -/
noncomputable def coverTree185 : Cover.Tree Split :=
  .cert (certificate1458)

/-- The tree of the case [13, 55]. -/
noncomputable def coverTree186 : Cover.Tree Split :=
  .cert (certificate1459)

/-- The tree of the case [14, 22]. -/
noncomputable def coverTree187 : Cover.Tree Split :=
  .cert (certificate1460)

/-- The tree of the case [14, 23]. -/
noncomputable def coverTree188 : Cover.Tree Split :=
  .cert (certificate1461)

/-- The tree of the case [14, 24]. -/
noncomputable def coverTree189 : Cover.Tree Split :=
  .cert (certificate1462)

/-- The tree of the case [14, 28]. -/
noncomputable def coverTree190 : Cover.Tree Split :=
  .cert (certificate1463)

/-- The tree of the case [14, 29]. -/
noncomputable def coverTree191 : Cover.Tree Split :=
  .cert (certificate1464)

/-- The tree of the case [14, 30]. -/
noncomputable def coverTree192 : Cover.Tree Split :=
  .cert (certificate1465)

/-- The tree of the case [14, 39]. -/
noncomputable def coverTree193 : Cover.Tree Split :=
  .cert (certificate1466)

/-- The tree of the case [14, 41]. -/
noncomputable def coverTree194 : Cover.Tree Split :=
  .cert (certificate1467)

/-- The tree of the case [14, 42]. -/
noncomputable def coverTree195 : Cover.Tree Split :=
  .cert (certificate1468)

/-- The tree of the case [14, 55]. -/
noncomputable def coverTree196 : Cover.Tree Split :=
  .cert (certificate1469)

/-- The tree of the case [15, 22]. -/
noncomputable def coverTree197 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1470), .cert (certificate1471)]

/-- The tree of the case [15, 23]. -/
noncomputable def coverTree198 : Cover.Tree Split :=
  .cert (certificate1472)

/-- The tree of the case [15, 24]. -/
noncomputable def coverTree199 : Cover.Tree Split :=
  .cert (certificate1473)

/-- The tree of the case [15, 28]. -/
noncomputable def coverTree200 : Cover.Tree Split :=
  .cert (certificate1474)

/-- The tree of the case [15, 29]. -/
noncomputable def coverTree201 : Cover.Tree Split :=
  .cert (certificate1475)

/-- The tree of the case [15, 30]. -/
noncomputable def coverTree202 : Cover.Tree Split :=
  .cert (certificate1476)

/-- The tree of the case [15, 39]. -/
noncomputable def coverTree203 : Cover.Tree Split :=
  .cert (certificate1477)

/-- The tree of the case [15, 41]. -/
noncomputable def coverTree204 : Cover.Tree Split :=
  .cert (certificate1478)

/-- The cases of chunk 5 with their trees. -/
noncomputable def chunk5 : List (List ℕ × Cover.Tree Split) :=
  [([13, 46], coverTree182),
    ([13, 48], coverTree183),
    ([13, 49], coverTree184),
    ([13, 50], coverTree185),
    ([13, 55], coverTree186),
    ([14, 22], coverTree187),
    ([14, 23], coverTree188),
    ([14, 24], coverTree189),
    ([14, 28], coverTree190),
    ([14, 29], coverTree191),
    ([14, 30], coverTree192),
    ([14, 39], coverTree193),
    ([14, 41], coverTree194),
    ([14, 42], coverTree195),
    ([14, 55], coverTree196),
    ([15, 22], coverTree197),
    ([15, 23], coverTree198),
    ([15, 24], coverTree199),
    ([15, 28], coverTree200),
    ([15, 29], coverTree201),
    ([15, 30], coverTree202),
    ([15, 39], coverTree203),
    ([15, 41], coverTree204)]

theorem chunk5_ok : chunk5.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
