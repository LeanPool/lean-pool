/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block4

public import LeanPool.Heilbronn.Nine.C1.OneLower.MixedCapsModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Mixed-caps one-lower cover, chunk 7 (generated)

11 cells, 2502 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(1, 0, 7)`. -/
noncomputable def tree7_0 : Cover.Tree MSplit :=
  .node (.tri 4 5 8) [.cert (certificate320), .node (.tri 1 6 8) [.cert (certificate321), .node
    (.tri 6 7 8) [.cert (certificate322), .cert (certificate323)]]]

/-- The tree of the cell `(1, 1, 0)`. -/
noncomputable def tree7_1 : Cover.Tree MSplit :=
  .node (.tri 5 6 8) [.cert (certificate324), .node (.tri 4 5 8) [.cert (certificate325), .cert
    (certificate326)]]

/-- The tree of the cell `(1, 1, 1)`. -/
noncomputable def tree7_2 : Cover.Tree MSplit :=
  .cert (certificate327)

/-- The tree of the cell `(1, 1, 2)`. -/
noncomputable def tree7_3 : Cover.Tree MSplit :=
  .cert (certificate328)

/-- The tree of the cell `(1, 1, 3)`. -/
noncomputable def tree7_4 : Cover.Tree MSplit :=
  .cert (certificate329)

/-- The tree of the cell `(1, 1, 4)`. -/
noncomputable def tree7_5 : Cover.Tree MSplit :=
  .cert (certificate330)

/-- The tree of the cell `(1, 1, 5)`. -/
noncomputable def tree7_6 : Cover.Tree MSplit :=
  .cert (certificate331)

/-- The tree of the cell `(1, 1, 6)`. -/
noncomputable def tree7_7 : Cover.Tree MSplit :=
  .cert (certificate332)

/-- The tree of the cell `(1, 1, 7)`. -/
noncomputable def tree7_8 : Cover.Tree MSplit :=
  .cert (certificate333)

/-- The tree of the cell `(1, 2, 0)`. -/
noncomputable def tree7_9 : Cover.Tree MSplit :=
  .cert (certificate334)

/-- The tree of the cell `(1, 2, 1)`. -/
noncomputable def tree7_10 : Cover.Tree MSplit :=
  .node (.tri 1 6 8) [.node (.tri 4 5 8) [.node (.tri 5 7 8) [.cert (certificate335), .cert
    (certificate336)], .cert (certificate337)], .cert (certificate338)]

/-- The cells of chunk 7 with their trees. -/
noncomputable def chunk7 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((1, 0, 7), tree7_0),
    ((1, 1, 0), tree7_1),
    ((1, 1, 1), tree7_2),
    ((1, 1, 2), tree7_3),
    ((1, 1, 3), tree7_4),
    ((1, 1, 4), tree7_5),
    ((1, 1, 5), tree7_6),
    ((1, 1, 6), tree7_7),
    ((1, 1, 7), tree7_8),
    ((1, 2, 0), tree7_9),
    ((1, 2, 1), tree7_10)]

theorem chunk7_ok : chunk7.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
