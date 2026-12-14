/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block4

public import LeanPool.Heilbronn.Nine.C1.OneLower.MixedCapsModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Mixed-caps one-lower cover, chunk 8 (generated)

26 cells, 2572 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(1, 2, 2)`. -/
noncomputable def coverTree275 : Cover.Tree MSplit :=
  .cert (certificate339)

/-- The tree of the cell `(1, 2, 3)`. -/
noncomputable def coverTree276 : Cover.Tree MSplit :=
  .cert (certificate340)

/-- The tree of the cell `(1, 2, 4)`. -/
noncomputable def coverTree277 : Cover.Tree MSplit :=
  .cert (certificate341)

/-- The tree of the cell `(1, 2, 5)`. -/
noncomputable def coverTree278 : Cover.Tree MSplit :=
  .node (.tri 1 6 8) [.node (.tri 2 7 8) [.cert (certificate342), .cert (certificate343)], .cert
    (certificate344)]

/-- The tree of the cell `(2, 0, 0)`. -/
noncomputable def coverTree279 : Cover.Tree MSplit :=
  .cert (certificate345)

/-- The tree of the cell `(2, 0, 1)`. -/
noncomputable def coverTree280 : Cover.Tree MSplit :=
  .cert (certificate346)

/-- The tree of the cell `(2, 0, 2)`. -/
noncomputable def coverTree281 : Cover.Tree MSplit :=
  .cert (certificate347)

/-- The tree of the cell `(2, 0, 3)`. -/
noncomputable def coverTree282 : Cover.Tree MSplit :=
  .cert (certificate348)

/-- The tree of the cell `(2, 0, 4)`. -/
noncomputable def coverTree283 : Cover.Tree MSplit :=
  .cert (certificate349)

/-- The tree of the cell `(2, 0, 5)`. -/
noncomputable def coverTree284 : Cover.Tree MSplit :=
  .cert (certificate350)

/-- The tree of the cell `(2, 0, 6)`. -/
noncomputable def coverTree285 : Cover.Tree MSplit :=
  .cert (certificate351)

/-- The tree of the cell `(2, 0, 7)`. -/
noncomputable def coverTree286 : Cover.Tree MSplit :=
  .cert (certificate352)

/-- The tree of the cell `(2, 1, 0)`. -/
noncomputable def coverTree287 : Cover.Tree MSplit :=
  .cert (certificate353)

/-- The tree of the cell `(2, 1, 1)`. -/
noncomputable def coverTree288 : Cover.Tree MSplit :=
  .cert (certificate354)

/-- The tree of the cell `(2, 1, 2)`. -/
noncomputable def coverTree289 : Cover.Tree MSplit :=
  .cert (certificate355)

/-- The tree of the cell `(2, 1, 3)`. -/
noncomputable def coverTree290 : Cover.Tree MSplit :=
  .cert (certificate356)

/-- The tree of the cell `(2, 1, 4)`. -/
noncomputable def coverTree291 : Cover.Tree MSplit :=
  .cert (certificate357)

/-- The tree of the cell `(2, 1, 5)`. -/
noncomputable def coverTree292 : Cover.Tree MSplit :=
  .cert (certificate358)

/-- The tree of the cell `(2, 1, 6)`. -/
noncomputable def coverTree293 : Cover.Tree MSplit :=
  .cert (certificate359)

/-- The tree of the cell `(2, 1, 7)`. -/
noncomputable def coverTree294 : Cover.Tree MSplit :=
  .cert (certificate360)

/-- The tree of the cell `(2, 2, 0)`. -/
noncomputable def coverTree295 : Cover.Tree MSplit :=
  .cert (certificate361)

/-- The tree of the cell `(2, 2, 1)`. -/
noncomputable def coverTree296 : Cover.Tree MSplit :=
  .cert (certificate362)

/-- The tree of the cell `(2, 2, 2)`. -/
noncomputable def coverTree297 : Cover.Tree MSplit :=
  .cert (certificate363)

/-- The tree of the cell `(2, 2, 3)`. -/
noncomputable def coverTree298 : Cover.Tree MSplit :=
  .cert (certificate364)

/-- The tree of the cell `(2, 2, 4)`. -/
noncomputable def coverTree299 : Cover.Tree MSplit :=
  .cert (certificate365)

/-- The tree of the cell `(2, 2, 5)`. -/
noncomputable def coverTree300 : Cover.Tree MSplit :=
  .cert (certificate366)

/-- The cells of chunk 8 with their trees. -/
noncomputable def chunk8 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((1, 2, 2), coverTree275),
    ((1, 2, 3), coverTree276),
    ((1, 2, 4), coverTree277),
    ((1, 2, 5), coverTree278),
    ((2, 0, 0), coverTree279),
    ((2, 0, 1), coverTree280),
    ((2, 0, 2), coverTree281),
    ((2, 0, 3), coverTree282),
    ((2, 0, 4), coverTree283),
    ((2, 0, 5), coverTree284),
    ((2, 0, 6), coverTree285),
    ((2, 0, 7), coverTree286),
    ((2, 1, 0), coverTree287),
    ((2, 1, 1), coverTree288),
    ((2, 1, 2), coverTree289),
    ((2, 1, 3), coverTree290),
    ((2, 1, 4), coverTree291),
    ((2, 1, 5), coverTree292),
    ((2, 1, 6), coverTree293),
    ((2, 1, 7), coverTree294),
    ((2, 2, 0), coverTree295),
    ((2, 2, 1), coverTree296),
    ((2, 2, 2), coverTree297),
    ((2, 2, 3), coverTree298),
    ((2, 2, 4), coverTree299),
    ((2, 2, 5), coverTree300)]

theorem chunk8_ok : chunk8.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
