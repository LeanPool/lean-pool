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

/-! # Convex-top one-lower cover, chunk 3 (generated)

8 cells, 2415 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 1, 19)`. -/
noncomputable def coverTree120 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 4 7 8) [.node (.tri 5 7 8) [.cert (certificate95), .cert (certificate97)], .node
    (.tri 5 7 8) [.cert (certificate96), .cert (certificate98)]]

/-- The tree of the cell `(false, 1, 20)`. -/
noncomputable def coverTree121 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate100)

/-- The tree of the cell `(false, 1, 21)`. -/
noncomputable def coverTree122 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate101)

/-- The tree of the cell `(false, 1, 22)`. -/
noncomputable def coverTree123 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate102)

/-- The tree of the cell `(false, 1, 23)`. -/
noncomputable def coverTree124 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate103)

/-- The tree of the cell `(false, 1, 24)`. -/
noncomputable def coverTree125 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate104)

/-- The tree of the cell `(false, 1, 25)`. -/
noncomputable def coverTree126 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate105)

/-- The tree of the cell `(false, 1, 26)`. -/
noncomputable def coverTree127 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate106)

/-- The cells of chunk 3 with their trees. -/
noncomputable def chunk3 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 1, 19), coverTree120),
    ((false, 1, 20), coverTree121),
    ((false, 1, 21), coverTree122),
    ((false, 1, 22), coverTree123),
    ((false, 1, 23), coverTree124),
    ((false, 1, 24), coverTree125),
    ((false, 1, 25), coverTree126),
    ((false, 1, 26), coverTree127)]

theorem chunk3_ok : chunk3.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
