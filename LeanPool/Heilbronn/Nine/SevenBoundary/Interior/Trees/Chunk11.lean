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

/-! # Seven-boundary interior cover, chunk 11

The trees of 35 cases (2417 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [28, 46]. -/
noncomputable def coverTree391 : Cover.Tree Split :=
  .cert (certificate1608)

/-- The tree of the case [28, 48]. -/
noncomputable def coverTree392 : Cover.Tree Split :=
  .cert (certificate1609)

/-- The tree of the case [28, 49]. -/
noncomputable def coverTree393 : Cover.Tree Split :=
  .cert (certificate1610)

/-- The tree of the case [28, 50]. -/
noncomputable def coverTree394 : Cover.Tree Split :=
  .cert (certificate1611)

/-- The tree of the case [28, 55]. -/
noncomputable def coverTree395 : Cover.Tree Split :=
  .cert (certificate1612)

/-- The tree of the case [29, 31]. -/
noncomputable def coverTree396 : Cover.Tree Split :=
  .cert (certificate1613)

/-- The tree of the case [29, 32]. -/
noncomputable def coverTree397 : Cover.Tree Split :=
  .cert (certificate1614)

/-- The tree of the case [29, 33]. -/
noncomputable def coverTree398 : Cover.Tree Split :=
  .cert (certificate1615)

/-- The tree of the case [29, 34]. -/
noncomputable def coverTree399 : Cover.Tree Split :=
  .cert (certificate1616)

/-- The tree of the case [29, 35]. -/
noncomputable def coverTree400 : Cover.Tree Split :=
  .cert (certificate1617)

/-- The tree of the case [29, 36]. -/
noncomputable def coverTree401 : Cover.Tree Split :=
  .cert (certificate1618)

/-- The tree of the case [29, 39]. -/
noncomputable def coverTree402 : Cover.Tree Split :=
  .cert (certificate1619)

/-- The tree of the case [29, 44]. -/
noncomputable def coverTree403 : Cover.Tree Split :=
  .cert (certificate1620)

/-- The tree of the case [29, 45]. -/
noncomputable def coverTree404 : Cover.Tree Split :=
  .cert (certificate1621)

/-- The tree of the case [29, 46]. -/
noncomputable def coverTree405 : Cover.Tree Split :=
  .cert (certificate1622)

/-- The tree of the case [29, 48]. -/
noncomputable def coverTree406 : Cover.Tree Split :=
  .cert (certificate1623)

/-- The tree of the case [29, 49]. -/
noncomputable def coverTree407 : Cover.Tree Split :=
  .cert (certificate1624)

/-- The tree of the case [29, 50]. -/
noncomputable def coverTree408 : Cover.Tree Split :=
  .cert (certificate1625)

/-- The tree of the case [29, 55]. -/
noncomputable def coverTree409 : Cover.Tree Split :=
  .cert (certificate1626)

/-- The tree of the case [30, 31]. -/
noncomputable def coverTree410 : Cover.Tree Split :=
  .cert (certificate1627)

/-- The tree of the case [30, 32]. -/
noncomputable def coverTree411 : Cover.Tree Split :=
  .cert (certificate1628)

/-- The tree of the case [30, 33]. -/
noncomputable def coverTree412 : Cover.Tree Split :=
  .cert (certificate1629)

/-- The tree of the case [30, 34]. -/
noncomputable def coverTree413 : Cover.Tree Split :=
  .cert (certificate1630)

/-- The tree of the case [30, 35]. -/
noncomputable def coverTree414 : Cover.Tree Split :=
  .cert (certificate1631)

/-- The tree of the case [30, 36]. -/
noncomputable def coverTree415 : Cover.Tree Split :=
  .cert (certificate1632)

/-- The tree of the case [30, 39]. -/
noncomputable def coverTree416 : Cover.Tree Split :=
  .cert (certificate1633)

/-- The tree of the case [30, 44]. -/
noncomputable def coverTree417 : Cover.Tree Split :=
  .cert (certificate1634)

/-- The tree of the case [30, 45]. -/
noncomputable def coverTree418 : Cover.Tree Split :=
  .cert (certificate1635)

/-- The tree of the case [30, 46]. -/
noncomputable def coverTree419 : Cover.Tree Split :=
  .cert (certificate1636)

/-- The tree of the case [30, 48]. -/
noncomputable def coverTree420 : Cover.Tree Split :=
  .cert (certificate1637)

/-- The tree of the case [30, 49]. -/
noncomputable def coverTree421 : Cover.Tree Split :=
  .cert (certificate1638)

/-- The tree of the case [30, 50]. -/
noncomputable def coverTree422 : Cover.Tree Split :=
  .cert (certificate1639)

/-- The tree of the case [30, 55]. -/
noncomputable def coverTree423 : Cover.Tree Split :=
  .cert (certificate1640)

/-- The tree of the case [31, 39]. -/
noncomputable def coverTree424 : Cover.Tree Split :=
  .cert (certificate1641)

/-- The tree of the case [31, 41]. -/
noncomputable def coverTree425 : Cover.Tree Split :=
  .cert (certificate1642)

/-- The cases of chunk 11 with their trees. -/
noncomputable def chunk11 : List (List ℕ × Cover.Tree Split) :=
  [([28, 46], coverTree391),
    ([28, 48], coverTree392),
    ([28, 49], coverTree393),
    ([28, 50], coverTree394),
    ([28, 55], coverTree395),
    ([29, 31], coverTree396),
    ([29, 32], coverTree397),
    ([29, 33], coverTree398),
    ([29, 34], coverTree399),
    ([29, 35], coverTree400),
    ([29, 36], coverTree401),
    ([29, 39], coverTree402),
    ([29, 44], coverTree403),
    ([29, 45], coverTree404),
    ([29, 46], coverTree405),
    ([29, 48], coverTree406),
    ([29, 49], coverTree407),
    ([29, 50], coverTree408),
    ([29, 55], coverTree409),
    ([30, 31], coverTree410),
    ([30, 32], coverTree411),
    ([30, 33], coverTree412),
    ([30, 34], coverTree413),
    ([30, 35], coverTree414),
    ([30, 36], coverTree415),
    ([30, 39], coverTree416),
    ([30, 44], coverTree417),
    ([30, 45], coverTree418),
    ([30, 46], coverTree419),
    ([30, 48], coverTree420),
    ([30, 49], coverTree421),
    ([30, 50], coverTree422),
    ([30, 55], coverTree423),
    ([31, 39], coverTree424),
    ([31, 41], coverTree425)]

theorem chunk11_ok : chunk11.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
