/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block12

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 10

The trees of 25 cases (2461 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [26, 29]. -/
noncomputable def coverTree361 : Cover.Tree Split :=
  .cert (certificate1578)

/-- The tree of the case [26, 30]. -/
noncomputable def coverTree364 : Cover.Tree Split :=
  .cert (certificate1579)

/-- The tree of the case [26, 39]. -/
noncomputable def coverTree368 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1580), .node (.cut 8 (1 / 2)) [.node (.cut 8 (1 / 4))
    [.cert (certificate1581), .node (.cut 8 (3 / 8)) [.cert (certificate1582), .cert
    (certificate1583)]], .cert (certificate1584)]]

/-- The tree of the case [26, 41]. -/
noncomputable def coverTree369 : Cover.Tree Split :=
  .cert (certificate1585)

/-- The tree of the case [26, 42]. -/
noncomputable def coverTree370 : Cover.Tree Split :=
  .cert (certificate1586)

/-- The tree of the case [26, 55]. -/
noncomputable def coverTree371 : Cover.Tree Split :=
  .cert (certificate1587)

/-- The tree of the case [27, 28]. -/
noncomputable def coverTree372 : Cover.Tree Split :=
  .cert (certificate1588)

/-- The tree of the case [27, 29]. -/
noncomputable def coverTree373 : Cover.Tree Split :=
  .cert (certificate1589)

/-- The tree of the case [27, 30]. -/
noncomputable def coverTree374 : Cover.Tree Split :=
  .cert (certificate1590)

/-- The tree of the case [27, 39]. -/
noncomputable def coverTree375 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1591), .cert (certificate1592)]

/-- The tree of the case [27, 41]. -/
noncomputable def coverTree376 : Cover.Tree Split :=
  .cert (certificate1593)

/-- The tree of the case [27, 42]. -/
noncomputable def coverTree377 : Cover.Tree Split :=
  .cert (certificate1594)

/-- The tree of the case [27, 55]. -/
noncomputable def coverTree378 : Cover.Tree Split :=
  .cert (certificate1595)

/-- The tree of the case [28, 29]. -/
noncomputable def coverTree379 : Cover.Tree Split :=
  .cert (certificate1596)

/-- The tree of the case [28, 30]. -/
noncomputable def coverTree380 : Cover.Tree Split :=
  .cert (certificate1597)

/-- The tree of the case [28, 31]. -/
noncomputable def coverTree381 : Cover.Tree Split :=
  .cert (certificate1598)

/-- The tree of the case [28, 32]. -/
noncomputable def coverTree382 : Cover.Tree Split :=
  .cert (certificate1599)

/-- The tree of the case [28, 33]. -/
noncomputable def coverTree383 : Cover.Tree Split :=
  .cert (certificate1600)

/-- The tree of the case [28, 34]. -/
noncomputable def coverTree384 : Cover.Tree Split :=
  .cert (certificate1601)

/-- The tree of the case [28, 35]. -/
noncomputable def coverTree385 : Cover.Tree Split :=
  .cert (certificate1602)

/-- The tree of the case [28, 36]. -/
noncomputable def coverTree386 : Cover.Tree Split :=
  .cert (certificate1603)

/-- The tree of the case [28, 41]. -/
noncomputable def coverTree387 : Cover.Tree Split :=
  .cert (certificate1604)

/-- The tree of the case [28, 42]. -/
noncomputable def coverTree388 : Cover.Tree Split :=
  .cert (certificate1605)

/-- The tree of the case [28, 44]. -/
noncomputable def coverTree389 : Cover.Tree Split :=
  .cert (certificate1606)

/-- The tree of the case [28, 45]. -/
noncomputable def coverTree390 : Cover.Tree Split :=
  .cert (certificate1607)

/-- The cases of chunk 10 with their trees. -/
noncomputable def chunk10 : List (List ℕ × Cover.Tree Split) :=
  [([26, 29], coverTree361),
    ([26, 30], coverTree364),
    ([26, 39], coverTree368),
    ([26, 41], coverTree369),
    ([26, 42], coverTree370),
    ([26, 55], coverTree371),
    ([27, 28], coverTree372),
    ([27, 29], coverTree373),
    ([27, 30], coverTree374),
    ([27, 39], coverTree375),
    ([27, 41], coverTree376),
    ([27, 42], coverTree377),
    ([27, 55], coverTree378),
    ([28, 29], coverTree379),
    ([28, 30], coverTree380),
    ([28, 31], coverTree381),
    ([28, 32], coverTree382),
    ([28, 33], coverTree383),
    ([28, 34], coverTree384),
    ([28, 35], coverTree385),
    ([28, 36], coverTree386),
    ([28, 41], coverTree387),
    ([28, 42], coverTree388),
    ([28, 44], coverTree389),
    ([28, 45], coverTree390)]

theorem chunk10_ok : chunk10.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
