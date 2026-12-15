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

/-! # Convex-top one-lower cover, chunk 7 (generated)

10 cells, 2421 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 3, 7)`. -/
noncomputable def coverTree244 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate188)

/-- The tree of the cell `(false, 3, 8)`. -/
noncomputable def coverTree245 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate189)

/-- The tree of the cell `(false, 3, 9)`. -/
noncomputable def coverTree246 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 2 7 8) [.cert (certificate190), .cert (certificate191)]

/-- The tree of the cell `(false, 3, 10)`. -/
noncomputable def coverTree247 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate156)

/-- The tree of the cell `(false, 3, 11)`. -/
noncomputable def coverTree248 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate157)

/-- The tree of the cell `(false, 3, 12)`. -/
noncomputable def coverTree249 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate158)

/-- The tree of the cell `(false, 3, 13)`. -/
noncomputable def coverTree250 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate159)

/-- The tree of the cell `(false, 3, 14)`. -/
noncomputable def coverTree251 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate160)

/-- The tree of the cell `(false, 3, 15)`. -/
noncomputable def coverTree252 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate161)

/-- The tree of the cell `(false, 3, 16)`. -/
noncomputable def coverTree253 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate162)

/-- The cells of chunk 7 with their trees. -/
noncomputable def chunk7 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 3, 7), coverTree244),
    ((false, 3, 8), coverTree245),
    ((false, 3, 9), coverTree246),
    ((false, 3, 10), coverTree247),
    ((false, 3, 11), coverTree248),
    ((false, 3, 12), coverTree249),
    ((false, 3, 13), coverTree250),
    ((false, 3, 14), coverTree251),
    ((false, 3, 15), coverTree252),
    ((false, 3, 16), coverTree253)]

theorem chunk7_ok : chunk7.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
