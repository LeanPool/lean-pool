/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block1

public import LeanPool.Heilbronn.Nine.C1.OneLower.ConvexTopModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex-top one-lower cover, chunk 10 (generated)

16 cells, 2573 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(true, 2, 3)`. -/
noncomputable def coverTree361 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate25)

/-- The tree of the cell `(true, 2, 4)`. -/
noncomputable def coverTree364 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate26)

/-- The tree of the cell `(true, 2, 5)`. -/
noncomputable def coverTree368 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate27)

/-- The tree of the cell `(true, 2, 6)`. -/
noncomputable def coverTree369 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate28)

/-- The tree of the cell `(true, 2, 7)`. -/
noncomputable def coverTree370 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate29)

/-- The tree of the cell `(true, 2, 8)`. -/
noncomputable def coverTree371 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate30)

/-- The tree of the cell `(true, 2, 9)`. -/
noncomputable def coverTree372 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate31)

/-- The tree of the cell `(true, 3, 0)`. -/
noncomputable def coverTree373 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate32)

/-- The tree of the cell `(true, 3, 1)`. -/
noncomputable def coverTree374 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate33)

/-- The tree of the cell `(true, 3, 2)`. -/
noncomputable def coverTree375 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate34)

/-- The tree of the cell `(true, 3, 3)`. -/
noncomputable def coverTree376 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate35)

/-- The tree of the cell `(true, 3, 4)`. -/
noncomputable def coverTree377 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate36)

/-- The tree of the cell `(true, 3, 5)`. -/
noncomputable def coverTree378 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate37)

/-- The tree of the cell `(true, 3, 6)`. -/
noncomputable def coverTree379 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 3 7 8) [.cert (certificate38), .cert (certificate39)]

/-- The tree of the cell `(true, 3, 7)`. -/
noncomputable def coverTree380 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate40)

/-- The tree of the cell `(true, 3, 8)`. -/
noncomputable def coverTree381 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate41)

/-- The cells of chunk 10 with their trees. -/
noncomputable def chunk10 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((true, 2, 3), coverTree361),
    ((true, 2, 4), coverTree364),
    ((true, 2, 5), coverTree368),
    ((true, 2, 6), coverTree369),
    ((true, 2, 7), coverTree370),
    ((true, 2, 8), coverTree371),
    ((true, 2, 9), coverTree372),
    ((true, 3, 0), coverTree373),
    ((true, 3, 1), coverTree374),
    ((true, 3, 2), coverTree375),
    ((true, 3, 3), coverTree376),
    ((true, 3, 4), coverTree377),
    ((true, 3, 5), coverTree378),
    ((true, 3, 6), coverTree379),
    ((true, 3, 7), coverTree380),
    ((true, 3, 8), coverTree381)]

theorem chunk10_ok : chunk10.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2)
    = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
