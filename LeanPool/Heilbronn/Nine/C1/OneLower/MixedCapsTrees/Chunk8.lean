/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree8_0 : Cover.Tree MSplit :=
  .cert (certificate339)

/-- The tree of the cell `(1, 2, 3)`. -/
noncomputable def tree8_1 : Cover.Tree MSplit :=
  .cert (certificate340)

/-- The tree of the cell `(1, 2, 4)`. -/
noncomputable def tree8_2 : Cover.Tree MSplit :=
  .cert (certificate341)

/-- The tree of the cell `(1, 2, 5)`. -/
noncomputable def tree8_3 : Cover.Tree MSplit :=
  .node (.tri 1 6 8) [.node (.tri 2 7 8) [.cert (certificate342), .cert (certificate343)], .cert
    (certificate344)]

/-- The tree of the cell `(2, 0, 0)`. -/
noncomputable def tree8_4 : Cover.Tree MSplit :=
  .cert (certificate345)

/-- The tree of the cell `(2, 0, 1)`. -/
noncomputable def tree8_5 : Cover.Tree MSplit :=
  .cert (certificate346)

/-- The tree of the cell `(2, 0, 2)`. -/
noncomputable def tree8_6 : Cover.Tree MSplit :=
  .cert (certificate347)

/-- The tree of the cell `(2, 0, 3)`. -/
noncomputable def tree8_7 : Cover.Tree MSplit :=
  .cert (certificate348)

/-- The tree of the cell `(2, 0, 4)`. -/
noncomputable def tree8_8 : Cover.Tree MSplit :=
  .cert (certificate349)

/-- The tree of the cell `(2, 0, 5)`. -/
noncomputable def tree8_9 : Cover.Tree MSplit :=
  .cert (certificate350)

/-- The tree of the cell `(2, 0, 6)`. -/
noncomputable def tree8_10 : Cover.Tree MSplit :=
  .cert (certificate351)

/-- The tree of the cell `(2, 0, 7)`. -/
noncomputable def tree8_11 : Cover.Tree MSplit :=
  .cert (certificate352)

/-- The tree of the cell `(2, 1, 0)`. -/
noncomputable def tree8_12 : Cover.Tree MSplit :=
  .cert (certificate353)

/-- The tree of the cell `(2, 1, 1)`. -/
noncomputable def tree8_13 : Cover.Tree MSplit :=
  .cert (certificate354)

/-- The tree of the cell `(2, 1, 2)`. -/
noncomputable def tree8_14 : Cover.Tree MSplit :=
  .cert (certificate355)

/-- The tree of the cell `(2, 1, 3)`. -/
noncomputable def tree8_15 : Cover.Tree MSplit :=
  .cert (certificate356)

/-- The tree of the cell `(2, 1, 4)`. -/
noncomputable def tree8_16 : Cover.Tree MSplit :=
  .cert (certificate357)

/-- The tree of the cell `(2, 1, 5)`. -/
noncomputable def tree8_17 : Cover.Tree MSplit :=
  .cert (certificate358)

/-- The tree of the cell `(2, 1, 6)`. -/
noncomputable def tree8_18 : Cover.Tree MSplit :=
  .cert (certificate359)

/-- The tree of the cell `(2, 1, 7)`. -/
noncomputable def tree8_19 : Cover.Tree MSplit :=
  .cert (certificate360)

/-- The tree of the cell `(2, 2, 0)`. -/
noncomputable def tree8_20 : Cover.Tree MSplit :=
  .cert (certificate361)

/-- The tree of the cell `(2, 2, 1)`. -/
noncomputable def tree8_21 : Cover.Tree MSplit :=
  .cert (certificate362)

/-- The tree of the cell `(2, 2, 2)`. -/
noncomputable def tree8_22 : Cover.Tree MSplit :=
  .cert (certificate363)

/-- The tree of the cell `(2, 2, 3)`. -/
noncomputable def tree8_23 : Cover.Tree MSplit :=
  .cert (certificate364)

/-- The tree of the cell `(2, 2, 4)`. -/
noncomputable def tree8_24 : Cover.Tree MSplit :=
  .cert (certificate365)

/-- The tree of the cell `(2, 2, 5)`. -/
noncomputable def tree8_25 : Cover.Tree MSplit :=
  .cert (certificate366)

/-- The cells of chunk 8 with their trees. -/
noncomputable def chunk8 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((1, 2, 2), tree8_0),
    ((1, 2, 3), tree8_1),
    ((1, 2, 4), tree8_2),
    ((1, 2, 5), tree8_3),
    ((2, 0, 0), tree8_4),
    ((2, 0, 1), tree8_5),
    ((2, 0, 2), tree8_6),
    ((2, 0, 3), tree8_7),
    ((2, 0, 4), tree8_8),
    ((2, 0, 5), tree8_9),
    ((2, 0, 6), tree8_10),
    ((2, 0, 7), tree8_11),
    ((2, 1, 0), tree8_12),
    ((2, 1, 1), tree8_13),
    ((2, 1, 2), tree8_14),
    ((2, 1, 3), tree8_15),
    ((2, 1, 4), tree8_16),
    ((2, 1, 5), tree8_17),
    ((2, 1, 6), tree8_18),
    ((2, 1, 7), tree8_19),
    ((2, 2, 0), tree8_20),
    ((2, 2, 1), tree8_21),
    ((2, 2, 2), tree8_22),
    ((2, 2, 3), tree8_23),
    ((2, 2, 4), tree8_24),
    ((2, 2, 5), tree8_25)]

theorem chunk8_ok : chunk8.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
