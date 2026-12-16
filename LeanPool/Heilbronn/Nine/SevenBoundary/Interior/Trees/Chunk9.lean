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

/-! # Seven-boundary interior cover, chunk 9

The trees of 26 cases (2413 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [23, 55]. -/
noncomputable def coverTree329 : Cover.Tree Split :=
  .cert (certificate1550)

/-- The tree of the case [24, 25]. -/
noncomputable def coverTree330 : Cover.Tree Split :=
  .cert (certificate1551)

/-- The tree of the case [24, 26]. -/
noncomputable def coverTree331 : Cover.Tree Split :=
  .cert (certificate1552)

/-- The tree of the case [24, 27]. -/
noncomputable def coverTree332 : Cover.Tree Split :=
  .cert (certificate1553)

/-- The tree of the case [24, 28]. -/
noncomputable def coverTree333 : Cover.Tree Split :=
  .cert (certificate1554)

/-- The tree of the case [24, 31]. -/
noncomputable def coverTree334 : Cover.Tree Split :=
  .cert (certificate1555)

/-- The tree of the case [24, 32]. -/
noncomputable def coverTree335 : Cover.Tree Split :=
  .cert (certificate1556)

/-- The tree of the case [24, 33]. -/
noncomputable def coverTree336 : Cover.Tree Split :=
  .cert (certificate1557)

/-- The tree of the case [24, 34]. -/
noncomputable def coverTree337 : Cover.Tree Split :=
  .cert (certificate1558)

/-- The tree of the case [24, 35]. -/
noncomputable def coverTree338 : Cover.Tree Split :=
  .cert (certificate1559)

/-- The tree of the case [24, 36]. -/
noncomputable def coverTree339 : Cover.Tree Split :=
  .cert (certificate1560)

/-- The tree of the case [24, 44]. -/
noncomputable def coverTree340 : Cover.Tree Split :=
  .node (.cut 9 (1 / 2)) [.node (.cut 9 (1 / 4)) [.cert (certificate1561), .cert
    (certificate1562)], .cert (certificate1563)]

/-- The tree of the case [24, 45]. -/
noncomputable def coverTree341 : Cover.Tree Split :=
  .cert (certificate1564)

/-- The tree of the case [24, 46]. -/
noncomputable def coverTree342 : Cover.Tree Split :=
  .cert (certificate1565)

/-- The tree of the case [24, 48]. -/
noncomputable def coverTree343 : Cover.Tree Split :=
  .cert (certificate1566)

/-- The tree of the case [24, 49]. -/
noncomputable def coverTree344 : Cover.Tree Split :=
  .cert (certificate1567)

/-- The tree of the case [24, 50]. -/
noncomputable def coverTree345 : Cover.Tree Split :=
  .cert (certificate1568)

/-- The tree of the case [24, 55]. -/
noncomputable def coverTree346 : Cover.Tree Split :=
  .cert (certificate1569)

/-- The tree of the case [25, 28]. -/
noncomputable def coverTree347 : Cover.Tree Split :=
  .cert (certificate1570)

/-- The tree of the case [25, 29]. -/
noncomputable def coverTree348 : Cover.Tree Split :=
  .cert (certificate1571)

/-- The tree of the case [25, 30]. -/
noncomputable def coverTree349 : Cover.Tree Split :=
  .cert (certificate1572)

/-- The tree of the case [25, 39]. -/
noncomputable def coverTree350 : Cover.Tree Split :=
  .cert (certificate1573)

/-- The tree of the case [25, 41]. -/
noncomputable def coverTree351 : Cover.Tree Split :=
  .cert (certificate1574)

/-- The tree of the case [25, 42]. -/
noncomputable def coverTree352 : Cover.Tree Split :=
  .cert (certificate1575)

/-- The tree of the case [25, 55]. -/
noncomputable def coverTree353 : Cover.Tree Split :=
  .cert (certificate1576)

/-- The tree of the case [26, 28]. -/
noncomputable def coverTree354 : Cover.Tree Split :=
  .cert (certificate1577)

/-- The cases of chunk 9 with their trees. -/
noncomputable def chunk9 : List (List ℕ × Cover.Tree Split) :=
  [([23, 55], coverTree329),
    ([24, 25], coverTree330),
    ([24, 26], coverTree331),
    ([24, 27], coverTree332),
    ([24, 28], coverTree333),
    ([24, 31], coverTree334),
    ([24, 32], coverTree335),
    ([24, 33], coverTree336),
    ([24, 34], coverTree337),
    ([24, 35], coverTree338),
    ([24, 36], coverTree339),
    ([24, 44], coverTree340),
    ([24, 45], coverTree341),
    ([24, 46], coverTree342),
    ([24, 48], coverTree343),
    ([24, 49], coverTree344),
    ([24, 50], coverTree345),
    ([24, 55], coverTree346),
    ([25, 28], coverTree347),
    ([25, 29], coverTree348),
    ([25, 30], coverTree349),
    ([25, 39], coverTree350),
    ([25, 41], coverTree351),
    ([25, 42], coverTree352),
    ([25, 55], coverTree353),
    ([26, 28], coverTree354)]

theorem chunk9_ok : chunk9.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
