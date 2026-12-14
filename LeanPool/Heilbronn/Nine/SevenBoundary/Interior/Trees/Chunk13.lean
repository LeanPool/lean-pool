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

/-! # Seven-boundary interior cover, chunk 13

The trees of 19 cases (1699 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [39, 50]. -/
noncomputable def coverTree452 : Cover.Tree Split :=
  .cert (certificate1671)

/-- The tree of the case [39, 55]. -/
noncomputable def coverTree453 : Cover.Tree Split :=
  .cert (certificate1672)

/-- The tree of the case [41, 44]. -/
noncomputable def coverTree454 : Cover.Tree Split :=
  .cert (certificate1673)

/-- The tree of the case [41, 45]. -/
noncomputable def coverTree455 : Cover.Tree Split :=
  .cert (certificate1674)

/-- The tree of the case [41, 46]. -/
noncomputable def coverTree456 : Cover.Tree Split :=
  .cert (certificate1675)

/-- The tree of the case [41, 48]. -/
noncomputable def coverTree457 : Cover.Tree Split :=
  .cert (certificate1676)

/-- The tree of the case [41, 49]. -/
noncomputable def coverTree458 : Cover.Tree Split :=
  .cert (certificate1677)

/-- The tree of the case [41, 50]. -/
noncomputable def coverTree459 : Cover.Tree Split :=
  .cert (certificate1678)

/-- The tree of the case [41, 55]. -/
noncomputable def coverTree460 : Cover.Tree Split :=
  .cert (certificate1679)

/-- The tree of the case [42, 44]. -/
noncomputable def coverTree461 : Cover.Tree Split :=
  .cert (certificate1680)

/-- The tree of the case [42, 45]. -/
noncomputable def coverTree462 : Cover.Tree Split :=
  .cert (certificate1681)

/-- The tree of the case [42, 46]. -/
noncomputable def coverTree463 : Cover.Tree Split :=
  .cert (certificate1682)

/-- The tree of the case [42, 48]. -/
noncomputable def coverTree464 : Cover.Tree Split :=
  .cert (certificate1683)

/-- The tree of the case [42, 49]. -/
noncomputable def coverTree465 : Cover.Tree Split :=
  .cert (certificate1684)

/-- The tree of the case [42, 50]. -/
noncomputable def coverTree466 : Cover.Tree Split :=
  .cert (certificate1685)

/-- The tree of the case [42, 55]. -/
noncomputable def coverTree467 : Cover.Tree Split :=
  .cert (certificate1686)

/-- The tree of the case [44, 55]. -/
noncomputable def coverTree468 : Cover.Tree Split :=
  .node (.tri 4 7 8) [.cert (certificate1687), .cert (certificate1688)]

/-- The tree of the case [45, 55]. -/
noncomputable def coverTree469 : Cover.Tree Split :=
  .node (.tri 3 7 8) [.cert (certificate1689), .cert (certificate1690)]

/-- The tree of the case [46, 55]. -/
noncomputable def coverTree470 : Cover.Tree Split :=
  .cert (certificate1691)

/-- The cases of chunk 13 with their trees. -/
noncomputable def chunk13 : List (List ℕ × Cover.Tree Split) :=
  [([39, 50], coverTree452),
    ([39, 55], coverTree453),
    ([41, 44], coverTree454),
    ([41, 45], coverTree455),
    ([41, 46], coverTree456),
    ([41, 48], coverTree457),
    ([41, 49], coverTree458),
    ([41, 50], coverTree459),
    ([41, 55], coverTree460),
    ([42, 44], coverTree461),
    ([42, 45], coverTree462),
    ([42, 46], coverTree463),
    ([42, 48], coverTree464),
    ([42, 49], coverTree465),
    ([42, 50], coverTree466),
    ([42, 55], coverTree467),
    ([44, 55], coverTree468),
    ([45, 55], coverTree469),
    ([46, 55], coverTree470)]

theorem chunk13_ok : chunk13.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
