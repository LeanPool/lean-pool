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

/-! # Seven-boundary interior cover, chunk 8

The trees of 22 cases (2484 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [22, 46]. -/
noncomputable def coverTree275 : Cover.Tree Split :=
  .node (.cut 8 (1 / 2)) [.node (.cut 10 (1 / 2)) [.cert (certificate1524), .cert
    (certificate1525)], .node (.cut 10 (1 / 2)) [.node (.cut 9 (1 / 2)) [.cert (certificate1526),
    .cert (certificate1527)], .cert (certificate1528)]]

/-- The tree of the case [22, 48]. -/
noncomputable def coverTree276 : Cover.Tree Split :=
  .cert (certificate1529)

/-- The tree of the case [22, 49]. -/
noncomputable def coverTree277 : Cover.Tree Split :=
  .cert (certificate1530)

/-- The tree of the case [22, 50]. -/
noncomputable def coverTree278 : Cover.Tree Split :=
  .cert (certificate1531)

/-- The tree of the case [22, 55]. -/
noncomputable def coverTree279 : Cover.Tree Split :=
  .cert (certificate1532)

/-- The tree of the case [23, 25]. -/
noncomputable def coverTree280 : Cover.Tree Split :=
  .cert (certificate1533)

/-- The tree of the case [23, 26]. -/
noncomputable def coverTree281 : Cover.Tree Split :=
  .cert (certificate1534)

/-- The tree of the case [23, 27]. -/
noncomputable def coverTree282 : Cover.Tree Split :=
  .cert (certificate1535)

/-- The tree of the case [23, 28]. -/
noncomputable def coverTree283 : Cover.Tree Split :=
  .cert (certificate1536)

/-- The tree of the case [23, 31]. -/
noncomputable def coverTree284 : Cover.Tree Split :=
  .cert (certificate1537)

/-- The tree of the case [23, 32]. -/
noncomputable def coverTree285 : Cover.Tree Split :=
  .cert (certificate1538)

/-- The tree of the case [23, 33]. -/
noncomputable def coverTree286 : Cover.Tree Split :=
  .cert (certificate1539)

/-- The tree of the case [23, 34]. -/
noncomputable def coverTree287 : Cover.Tree Split :=
  .cert (certificate1540)

/-- The tree of the case [23, 35]. -/
noncomputable def coverTree288 : Cover.Tree Split :=
  .cert (certificate1541)

/-- The tree of the case [23, 36]. -/
noncomputable def coverTree289 : Cover.Tree Split :=
  .cert (certificate1542)

/-- The tree of the case [23, 39]. -/
noncomputable def coverTree290 : Cover.Tree Split :=
  .cert (certificate1543)

/-- The tree of the case [23, 44]. -/
noncomputable def coverTree291 : Cover.Tree Split :=
  .cert (certificate1544)

/-- The tree of the case [23, 45]. -/
noncomputable def coverTree292 : Cover.Tree Split :=
  .cert (certificate1545)

/-- The tree of the case [23, 46]. -/
noncomputable def coverTree293 : Cover.Tree Split :=
  .cert (certificate1546)

/-- The tree of the case [23, 48]. -/
noncomputable def coverTree294 : Cover.Tree Split :=
  .cert (certificate1547)

/-- The tree of the case [23, 49]. -/
noncomputable def coverTree295 : Cover.Tree Split :=
  .cert (certificate1548)

/-- The tree of the case [23, 50]. -/
noncomputable def coverTree296 : Cover.Tree Split :=
  .cert (certificate1549)

/-- The cases of chunk 8 with their trees. -/
noncomputable def chunk8 : List (List ℕ × Cover.Tree Split) :=
  [([22, 46], coverTree275),
    ([22, 48], coverTree276),
    ([22, 49], coverTree277),
    ([22, 50], coverTree278),
    ([22, 55], coverTree279),
    ([23, 25], coverTree280),
    ([23, 26], coverTree281),
    ([23, 27], coverTree282),
    ([23, 28], coverTree283),
    ([23, 31], coverTree284),
    ([23, 32], coverTree285),
    ([23, 33], coverTree286),
    ([23, 34], coverTree287),
    ([23, 35], coverTree288),
    ([23, 36], coverTree289),
    ([23, 39], coverTree290),
    ([23, 44], coverTree291),
    ([23, 45], coverTree292),
    ([23, 46], coverTree293),
    ([23, 48], coverTree294),
    ([23, 49], coverTree295),
    ([23, 50], coverTree296)]

theorem chunk8_ok : chunk8.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
