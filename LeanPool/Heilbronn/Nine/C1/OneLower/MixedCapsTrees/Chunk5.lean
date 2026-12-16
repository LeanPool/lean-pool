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

/-! # Mixed-caps one-lower cover, chunk 5 (generated)

9 cells, 2342 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerMixedCaps.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 1, 4)`. -/
noncomputable def coverTree182 : Cover.Tree MSplit :=
  .cert (certificate289)

/-- The tree of the cell `(0, 1, 5)`. -/
noncomputable def coverTree183 : Cover.Tree MSplit :=
  .node (.tri 0 7 8) [.cert (certificate290), .cert (certificate291)]

/-- The tree of the cell `(0, 1, 6)`. -/
noncomputable def coverTree184 : Cover.Tree MSplit :=
  .cert (certificate292)

/-- The tree of the cell `(0, 1, 7)`. -/
noncomputable def coverTree185 : Cover.Tree MSplit :=
  .node (.tri 4 5 8) [.cert (certificate293), .cert (certificate294)]

/-- The tree of the cell `(0, 2, 0)`. -/
noncomputable def coverTree186 : Cover.Tree MSplit :=
  .node (.tri 1 6 8) [.cert (certificate295), .cert (certificate296)]

/-- The tree of the cell `(0, 2, 1)`. -/
noncomputable def coverTree187 : Cover.Tree MSplit :=
  .cert (certificate297)

/-- The tree of the cell `(0, 2, 2)`. -/
noncomputable def coverTree188 : Cover.Tree MSplit :=
  .cert (certificate298)

/-- The tree of the cell `(0, 2, 3)`. -/
noncomputable def coverTree189 : Cover.Tree MSplit :=
  .node (.tri 4 5 8) [.cert (certificate299), .node (.tri 2 7 8) [.node (.tri 6 7 8) [.cert
    (certificate300), .cert (certificate301)], .node (.tri 3 5 8) [.cert (certificate302), .cert
    (certificate303)]]]

/-- The tree of the cell `(0, 2, 4)`. -/
noncomputable def coverTree190 : Cover.Tree MSplit :=
  .cert (certificate304)

/-- The cells of chunk 5 with their trees. -/
noncomputable def chunk5 : List ((ℕ × ℕ × ℕ) × Cover.Tree MSplit) :=
  [((0, 1, 4), coverTree182),
    ((0, 1, 5), coverTree183),
    ((0, 1, 6), coverTree184),
    ((0, 1, 7), coverTree185),
    ((0, 2, 0), coverTree186),
    ((0, 2, 1), coverTree187),
    ((0, 2, 2), coverTree188),
    ((0, 2, 3), coverTree189),
    ((0, 2, 4), coverTree190)]

theorem chunk5_ok : chunk5.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerMixedCaps.Model
