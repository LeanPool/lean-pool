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

/-! # Convex-top one-lower cover, chunk 0 (generated)

16 cells, 2182 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 0, 4)`. -/
noncomputable def coverTree3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate79)

/-- The tree of the cell `(false, 0, 5)`. -/
noncomputable def coverTree6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate80)

/-- The tree of the cell `(false, 0, 6)`. -/
noncomputable def coverTree8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate81)

/-- The tree of the cell `(false, 0, 7)`. -/
noncomputable def coverTree10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate82)

/-- The tree of the cell `(false, 0, 8)`. -/
noncomputable def coverTree11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate83)

/-- The tree of the cell `(false, 0, 9)`. -/
noncomputable def coverTree12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate84)

/-- The tree of the cell `(false, 0, 10)`. -/
noncomputable def coverTree13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate53)

/-- The tree of the cell `(false, 0, 11)`. -/
noncomputable def coverTree14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate54)

/-- The tree of the cell `(false, 0, 12)`. -/
noncomputable def coverTree15 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate55)

/-- The tree of the cell `(false, 0, 13)`. -/
noncomputable def coverTree16 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate56)

/-- The tree of the cell `(false, 0, 14)`. -/
noncomputable def coverTree17 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate57)

/-- The tree of the cell `(false, 0, 15)`. -/
noncomputable def coverTree18 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate58)

/-- The tree of the cell `(false, 0, 16)`. -/
noncomputable def coverTree19 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate59)

/-- The tree of the cell `(false, 0, 17)`. -/
noncomputable def coverTree20 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate60)

/-- The tree of the cell `(false, 0, 18)`. -/
noncomputable def coverTree21 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate61)

/-- The tree of the cell `(false, 0, 19)`. -/
noncomputable def coverTree22 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate62)

/-- The cells of chunk 0 with their trees. -/
noncomputable def chunk0 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 0, 4), coverTree3),
    ((false, 0, 5), coverTree6),
    ((false, 0, 6), coverTree8),
    ((false, 0, 7), coverTree10),
    ((false, 0, 8), coverTree11),
    ((false, 0, 9), coverTree12),
    ((false, 0, 10), coverTree13),
    ((false, 0, 11), coverTree14),
    ((false, 0, 12), coverTree15),
    ((false, 0, 13), coverTree16),
    ((false, 0, 14), coverTree17),
    ((false, 0, 15), coverTree18),
    ((false, 0, 16), coverTree19),
    ((false, 0, 17), coverTree20),
    ((false, 0, 18), coverTree21),
    ((false, 0, 19), coverTree22)]

theorem chunk0_ok : chunk0.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
