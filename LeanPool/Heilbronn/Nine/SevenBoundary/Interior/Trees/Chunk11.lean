/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree11_0 : Cover.Tree Split :=
  .cert (certificate1608)

/-- The tree of the case [28, 48]. -/
noncomputable def tree11_1 : Cover.Tree Split :=
  .cert (certificate1609)

/-- The tree of the case [28, 49]. -/
noncomputable def tree11_2 : Cover.Tree Split :=
  .cert (certificate1610)

/-- The tree of the case [28, 50]. -/
noncomputable def tree11_3 : Cover.Tree Split :=
  .cert (certificate1611)

/-- The tree of the case [28, 55]. -/
noncomputable def tree11_4 : Cover.Tree Split :=
  .cert (certificate1612)

/-- The tree of the case [29, 31]. -/
noncomputable def tree11_5 : Cover.Tree Split :=
  .cert (certificate1613)

/-- The tree of the case [29, 32]. -/
noncomputable def tree11_6 : Cover.Tree Split :=
  .cert (certificate1614)

/-- The tree of the case [29, 33]. -/
noncomputable def tree11_7 : Cover.Tree Split :=
  .cert (certificate1615)

/-- The tree of the case [29, 34]. -/
noncomputable def tree11_8 : Cover.Tree Split :=
  .cert (certificate1616)

/-- The tree of the case [29, 35]. -/
noncomputable def tree11_9 : Cover.Tree Split :=
  .cert (certificate1617)

/-- The tree of the case [29, 36]. -/
noncomputable def tree11_10 : Cover.Tree Split :=
  .cert (certificate1618)

/-- The tree of the case [29, 39]. -/
noncomputable def tree11_11 : Cover.Tree Split :=
  .cert (certificate1619)

/-- The tree of the case [29, 44]. -/
noncomputable def tree11_12 : Cover.Tree Split :=
  .cert (certificate1620)

/-- The tree of the case [29, 45]. -/
noncomputable def tree11_13 : Cover.Tree Split :=
  .cert (certificate1621)

/-- The tree of the case [29, 46]. -/
noncomputable def tree11_14 : Cover.Tree Split :=
  .cert (certificate1622)

/-- The tree of the case [29, 48]. -/
noncomputable def tree11_15 : Cover.Tree Split :=
  .cert (certificate1623)

/-- The tree of the case [29, 49]. -/
noncomputable def tree11_16 : Cover.Tree Split :=
  .cert (certificate1624)

/-- The tree of the case [29, 50]. -/
noncomputable def tree11_17 : Cover.Tree Split :=
  .cert (certificate1625)

/-- The tree of the case [29, 55]. -/
noncomputable def tree11_18 : Cover.Tree Split :=
  .cert (certificate1626)

/-- The tree of the case [30, 31]. -/
noncomputable def tree11_19 : Cover.Tree Split :=
  .cert (certificate1627)

/-- The tree of the case [30, 32]. -/
noncomputable def tree11_20 : Cover.Tree Split :=
  .cert (certificate1628)

/-- The tree of the case [30, 33]. -/
noncomputable def tree11_21 : Cover.Tree Split :=
  .cert (certificate1629)

/-- The tree of the case [30, 34]. -/
noncomputable def tree11_22 : Cover.Tree Split :=
  .cert (certificate1630)

/-- The tree of the case [30, 35]. -/
noncomputable def tree11_23 : Cover.Tree Split :=
  .cert (certificate1631)

/-- The tree of the case [30, 36]. -/
noncomputable def tree11_24 : Cover.Tree Split :=
  .cert (certificate1632)

/-- The tree of the case [30, 39]. -/
noncomputable def tree11_25 : Cover.Tree Split :=
  .cert (certificate1633)

/-- The tree of the case [30, 44]. -/
noncomputable def tree11_26 : Cover.Tree Split :=
  .cert (certificate1634)

/-- The tree of the case [30, 45]. -/
noncomputable def tree11_27 : Cover.Tree Split :=
  .cert (certificate1635)

/-- The tree of the case [30, 46]. -/
noncomputable def tree11_28 : Cover.Tree Split :=
  .cert (certificate1636)

/-- The tree of the case [30, 48]. -/
noncomputable def tree11_29 : Cover.Tree Split :=
  .cert (certificate1637)

/-- The tree of the case [30, 49]. -/
noncomputable def tree11_30 : Cover.Tree Split :=
  .cert (certificate1638)

/-- The tree of the case [30, 50]. -/
noncomputable def tree11_31 : Cover.Tree Split :=
  .cert (certificate1639)

/-- The tree of the case [30, 55]. -/
noncomputable def tree11_32 : Cover.Tree Split :=
  .cert (certificate1640)

/-- The tree of the case [31, 39]. -/
noncomputable def tree11_33 : Cover.Tree Split :=
  .cert (certificate1641)

/-- The tree of the case [31, 41]. -/
noncomputable def tree11_34 : Cover.Tree Split :=
  .cert (certificate1642)

/-- The cases of chunk 11 with their trees. -/
noncomputable def chunk11 : List (List ℕ × Cover.Tree Split) :=
  [([28, 46], tree11_0),
    ([28, 48], tree11_1),
    ([28, 49], tree11_2),
    ([28, 50], tree11_3),
    ([28, 55], tree11_4),
    ([29, 31], tree11_5),
    ([29, 32], tree11_6),
    ([29, 33], tree11_7),
    ([29, 34], tree11_8),
    ([29, 35], tree11_9),
    ([29, 36], tree11_10),
    ([29, 39], tree11_11),
    ([29, 44], tree11_12),
    ([29, 45], tree11_13),
    ([29, 46], tree11_14),
    ([29, 48], tree11_15),
    ([29, 49], tree11_16),
    ([29, 50], tree11_17),
    ([29, 55], tree11_18),
    ([30, 31], tree11_19),
    ([30, 32], tree11_20),
    ([30, 33], tree11_21),
    ([30, 34], tree11_22),
    ([30, 35], tree11_23),
    ([30, 36], tree11_24),
    ([30, 39], tree11_25),
    ([30, 44], tree11_26),
    ([30, 45], tree11_27),
    ([30, 46], tree11_28),
    ([30, 48], tree11_29),
    ([30, 49], tree11_30),
    ([30, 50], tree11_31),
    ([30, 55], tree11_32),
    ([31, 39], tree11_33),
    ([31, 41], tree11_34)]

theorem chunk11_ok : chunk11.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
