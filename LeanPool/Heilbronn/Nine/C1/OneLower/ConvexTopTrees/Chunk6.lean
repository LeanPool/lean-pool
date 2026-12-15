/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block2

public import LeanPool.Heilbronn.Nine.C1.OneLower.ConvexTopModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex-top one-lower cover, chunk 6 (generated)

16 cells, 2371 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 2, 24)`. -/
noncomputable def coverTree217 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate138)

/-- The tree of the cell `(false, 2, 25)`. -/
noncomputable def coverTree218 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate139)

/-- The tree of the cell `(false, 2, 26)`. -/
noncomputable def coverTree219 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate140)

/-- The tree of the cell `(false, 2, 27)`. -/
noncomputable def coverTree220 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate141)

/-- The tree of the cell `(false, 2, 28)`. -/
noncomputable def coverTree221 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate142)

/-- The tree of the cell `(false, 2, 29)`. -/
noncomputable def coverTree222 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate143)

/-- The tree of the cell `(false, 2, 30)`. -/
noncomputable def coverTree223 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate145)

/-- The tree of the cell `(false, 2, 31)`. -/
noncomputable def coverTree224 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate146)

/-- The tree of the cell `(false, 2, 32)`. -/
noncomputable def coverTree225 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate147)

/-- The tree of the cell `(false, 3, 0)`. -/
noncomputable def coverTree226 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate155)

/-- The tree of the cell `(false, 3, 1)`. -/
noncomputable def coverTree227 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate169)

/-- The tree of the cell `(false, 3, 2)`. -/
noncomputable def coverTree228 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate180)

/-- The tree of the cell `(false, 3, 3)`. -/
noncomputable def coverTree229 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate184)

/-- The tree of the cell `(false, 3, 4)`. -/
noncomputable def coverTree230 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate185)

/-- The tree of the cell `(false, 3, 5)`. -/
noncomputable def coverTree231 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate186)

/-- The tree of the cell `(false, 3, 6)`. -/
noncomputable def coverTree232 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate187)

/-- The cells of chunk 6 with their trees. -/
noncomputable def chunk6 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 2, 24), coverTree217),
    ((false, 2, 25), coverTree218),
    ((false, 2, 26), coverTree219),
    ((false, 2, 27), coverTree220),
    ((false, 2, 28), coverTree221),
    ((false, 2, 29), coverTree222),
    ((false, 2, 30), coverTree223),
    ((false, 2, 31), coverTree224),
    ((false, 2, 32), coverTree225),
    ((false, 3, 0), coverTree226),
    ((false, 3, 1), coverTree227),
    ((false, 3, 2), coverTree228),
    ((false, 3, 3), coverTree229),
    ((false, 3, 4), coverTree230),
    ((false, 3, 5), coverTree231),
    ((false, 3, 6), coverTree232)]

theorem chunk6_ok : chunk6.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
