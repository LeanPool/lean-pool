/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree6_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate138)

/-- The tree of the cell `(false, 2, 25)`. -/
noncomputable def tree6_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate139)

/-- The tree of the cell `(false, 2, 26)`. -/
noncomputable def tree6_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate140)

/-- The tree of the cell `(false, 2, 27)`. -/
noncomputable def tree6_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate141)

/-- The tree of the cell `(false, 2, 28)`. -/
noncomputable def tree6_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate142)

/-- The tree of the cell `(false, 2, 29)`. -/
noncomputable def tree6_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate143)

/-- The tree of the cell `(false, 2, 30)`. -/
noncomputable def tree6_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate145)

/-- The tree of the cell `(false, 2, 31)`. -/
noncomputable def tree6_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate146)

/-- The tree of the cell `(false, 2, 32)`. -/
noncomputable def tree6_8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate147)

/-- The tree of the cell `(false, 3, 0)`. -/
noncomputable def tree6_9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate155)

/-- The tree of the cell `(false, 3, 1)`. -/
noncomputable def tree6_10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate169)

/-- The tree of the cell `(false, 3, 2)`. -/
noncomputable def tree6_11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate180)

/-- The tree of the cell `(false, 3, 3)`. -/
noncomputable def tree6_12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate184)

/-- The tree of the cell `(false, 3, 4)`. -/
noncomputable def tree6_13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate185)

/-- The tree of the cell `(false, 3, 5)`. -/
noncomputable def tree6_14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate186)

/-- The tree of the cell `(false, 3, 6)`. -/
noncomputable def tree6_15 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate187)

/-- The cells of chunk 6 with their trees. -/
noncomputable def chunk6 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 2, 24), tree6_0),
    ((false, 2, 25), tree6_1),
    ((false, 2, 26), tree6_2),
    ((false, 2, 27), tree6_3),
    ((false, 2, 28), tree6_4),
    ((false, 2, 29), tree6_5),
    ((false, 2, 30), tree6_6),
    ((false, 2, 31), tree6_7),
    ((false, 2, 32), tree6_8),
    ((false, 3, 0), tree6_9),
    ((false, 3, 1), tree6_10),
    ((false, 3, 2), tree6_11),
    ((false, 3, 3), tree6_12),
    ((false, 3, 4), tree6_13),
    ((false, 3, 5), tree6_14),
    ((false, 3, 6), tree6_15)]

theorem chunk6_ok : chunk6.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
