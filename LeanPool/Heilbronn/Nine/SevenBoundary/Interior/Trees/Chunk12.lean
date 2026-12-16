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

/-! # Seven-boundary interior cover, chunk 12

The trees of 26 cases (2483 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [31, 42]. -/
noncomputable def coverTree426 : Cover.Tree Split :=
  .cert (certificate1643)

/-- The tree of the case [31, 55]. -/
noncomputable def coverTree427 : Cover.Tree Split :=
  .cert (certificate1644)

/-- The tree of the case [32, 39]. -/
noncomputable def coverTree428 : Cover.Tree Split :=
  .cert (certificate1645)

/-- The tree of the case [32, 41]. -/
noncomputable def coverTree429 : Cover.Tree Split :=
  .cert (certificate1646)

/-- The tree of the case [32, 42]. -/
noncomputable def coverTree430 : Cover.Tree Split :=
  .cert (certificate1647)

/-- The tree of the case [32, 55]. -/
noncomputable def coverTree431 : Cover.Tree Split :=
  .cert (certificate1648)

/-- The tree of the case [33, 39]. -/
noncomputable def coverTree432 : Cover.Tree Split :=
  .node (.tri 1 7 8) [.cert (certificate1649), .node (.cut 9 (1 / 2)) [.cert (certificate1650),
    .cert (certificate1651)]]

/-- The tree of the case [33, 41]. -/
noncomputable def coverTree433 : Cover.Tree Split :=
  .cert (certificate1652)

/-- The tree of the case [33, 42]. -/
noncomputable def coverTree434 : Cover.Tree Split :=
  .cert (certificate1653)

/-- The tree of the case [33, 55]. -/
noncomputable def coverTree435 : Cover.Tree Split :=
  .cert (certificate1654)

/-- The tree of the case [34, 39]. -/
noncomputable def coverTree436 : Cover.Tree Split :=
  .cert (certificate1655)

/-- The tree of the case [34, 41]. -/
noncomputable def coverTree437 : Cover.Tree Split :=
  .cert (certificate1656)

/-- The tree of the case [34, 42]. -/
noncomputable def coverTree438 : Cover.Tree Split :=
  .cert (certificate1657)

/-- The tree of the case [35, 39]. -/
noncomputable def coverTree439 : Cover.Tree Split :=
  .cert (certificate1658)

/-- The tree of the case [35, 41]. -/
noncomputable def coverTree440 : Cover.Tree Split :=
  .cert (certificate1659)

/-- The tree of the case [35, 42]. -/
noncomputable def coverTree441 : Cover.Tree Split :=
  .cert (certificate1660)

/-- The tree of the case [36, 39]. -/
noncomputable def coverTree442 : Cover.Tree Split :=
  .cert (certificate1661)

/-- The tree of the case [36, 41]. -/
noncomputable def coverTree443 : Cover.Tree Split :=
  .cert (certificate1662)

/-- The tree of the case [36, 42]. -/
noncomputable def coverTree444 : Cover.Tree Split :=
  .cert (certificate1663)

/-- The tree of the case [39, 41]. -/
noncomputable def coverTree445 : Cover.Tree Split :=
  .cert (certificate1664)

/-- The tree of the case [39, 42]. -/
noncomputable def coverTree446 : Cover.Tree Split :=
  .cert (certificate1665)

/-- The tree of the case [39, 44]. -/
noncomputable def coverTree447 : Cover.Tree Split :=
  .cert (certificate1666)

/-- The tree of the case [39, 45]. -/
noncomputable def coverTree448 : Cover.Tree Split :=
  .cert (certificate1667)

/-- The tree of the case [39, 46]. -/
noncomputable def coverTree449 : Cover.Tree Split :=
  .cert (certificate1668)

/-- The tree of the case [39, 48]. -/
noncomputable def coverTree450 : Cover.Tree Split :=
  .cert (certificate1669)

/-- The tree of the case [39, 49]. -/
noncomputable def coverTree451 : Cover.Tree Split :=
  .cert (certificate1670)

/-- The cases of chunk 12 with their trees. -/
noncomputable def chunk12 : List (List ℕ × Cover.Tree Split) :=
  [([31, 42], coverTree426),
    ([31, 55], coverTree427),
    ([32, 39], coverTree428),
    ([32, 41], coverTree429),
    ([32, 42], coverTree430),
    ([32, 55], coverTree431),
    ([33, 39], coverTree432),
    ([33, 41], coverTree433),
    ([33, 42], coverTree434),
    ([33, 55], coverTree435),
    ([34, 39], coverTree436),
    ([34, 41], coverTree437),
    ([34, 42], coverTree438),
    ([35, 39], coverTree439),
    ([35, 41], coverTree440),
    ([35, 42], coverTree441),
    ([36, 39], coverTree442),
    ([36, 41], coverTree443),
    ([36, 42], coverTree444),
    ([39, 41], coverTree445),
    ([39, 42], coverTree446),
    ([39, 44], coverTree447),
    ([39, 45], coverTree448),
    ([39, 46], coverTree449),
    ([39, 48], coverTree450),
    ([39, 49], coverTree451)]

theorem chunk12_ok : chunk12.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
