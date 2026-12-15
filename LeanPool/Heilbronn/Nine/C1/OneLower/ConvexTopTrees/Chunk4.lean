/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block1
public import LeanPool.Heilbronn.Nine.CertificateData.Block2

public import LeanPool.Heilbronn.Nine.C1.OneLower.ConvexTopModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex-top one-lower cover, chunk 4 (generated)

15 cells, 2445 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 1, 27)`. -/
noncomputable def coverTree150 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 5 7 8) [.cert (certificate107), .cert (certificate108)]

/-- The tree of the cell `(false, 1, 28)`. -/
noncomputable def coverTree151 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate109)

/-- The tree of the cell `(false, 1, 29)`. -/
noncomputable def coverTree152 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate110)

/-- The tree of the cell `(false, 1, 30)`. -/
noncomputable def coverTree153 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate112)

/-- The tree of the cell `(false, 1, 31)`. -/
noncomputable def coverTree154 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate113)

/-- The tree of the cell `(false, 1, 32)`. -/
noncomputable def coverTree155 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate114)

/-- The tree of the cell `(false, 2, 0)`. -/
noncomputable def coverTree156 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate122)

/-- The tree of the cell `(false, 2, 1)`. -/
noncomputable def coverTree157 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate133)

/-- The tree of the cell `(false, 2, 2)`. -/
noncomputable def coverTree158 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate144)

/-- The tree of the cell `(false, 2, 3)`. -/
noncomputable def coverTree159 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate148)

/-- The tree of the cell `(false, 2, 4)`. -/
noncomputable def coverTree160 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate149)

/-- The tree of the cell `(false, 2, 5)`. -/
noncomputable def coverTree161 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate150)

/-- The tree of the cell `(false, 2, 6)`. -/
noncomputable def coverTree162 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate151)

/-- The tree of the cell `(false, 2, 7)`. -/
noncomputable def coverTree163 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate152)

/-- The tree of the cell `(false, 2, 8)`. -/
noncomputable def coverTree164 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate153)

/-- The cells of chunk 4 with their trees. -/
noncomputable def chunk4 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 1, 27), coverTree150),
    ((false, 1, 28), coverTree151),
    ((false, 1, 29), coverTree152),
    ((false, 1, 30), coverTree153),
    ((false, 1, 31), coverTree154),
    ((false, 1, 32), coverTree155),
    ((false, 2, 0), coverTree156),
    ((false, 2, 1), coverTree157),
    ((false, 2, 2), coverTree158),
    ((false, 2, 3), coverTree159),
    ((false, 2, 4), coverTree160),
    ((false, 2, 5), coverTree161),
    ((false, 2, 6), coverTree162),
    ((false, 2, 7), coverTree163),
    ((false, 2, 8), coverTree164)]

theorem chunk4_ok : chunk4.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
