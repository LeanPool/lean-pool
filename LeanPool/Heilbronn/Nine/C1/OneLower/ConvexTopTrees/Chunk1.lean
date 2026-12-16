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

/-! # Convex-top one-lower cover, chunk 1 (generated)

17 cells, 2540 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 0, 20)`. -/
noncomputable def coverTree45 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 4 7 8) [.node (.tri 5 7 8) [.cert (certificate63), .cert (certificate65)], .node
    (.tri 5 7 8) [.cert (certificate64), .cert (certificate66)]]

/-- The tree of the cell `(false, 0, 21)`. -/
noncomputable def coverTree48 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate67)

/-- The tree of the cell `(false, 0, 22)`. -/
noncomputable def coverTree50 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate68)

/-- The tree of the cell `(false, 0, 23)`. -/
noncomputable def coverTree51 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate69)

/-- The tree of the cell `(false, 0, 24)`. -/
noncomputable def coverTree52 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate70)

/-- The tree of the cell `(false, 0, 25)`. -/
noncomputable def coverTree53 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate71)

/-- The tree of the cell `(false, 0, 26)`. -/
noncomputable def coverTree54 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate72)

/-- The tree of the cell `(false, 0, 27)`. -/
noncomputable def coverTree55 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate73)

/-- The tree of the cell `(false, 0, 28)`. -/
noncomputable def coverTree56 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate74)

/-- The tree of the cell `(false, 0, 29)`. -/
noncomputable def coverTree57 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate75)

/-- The tree of the cell `(false, 0, 30)`. -/
noncomputable def coverTree58 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate76)

/-- The tree of the cell `(false, 0, 31)`. -/
noncomputable def coverTree59 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate77)

/-- The tree of the cell `(false, 0, 32)`. -/
noncomputable def coverTree60 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate78)

/-- The tree of the cell `(false, 1, 0)`. -/
noncomputable def coverTree61 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate85)

/-- The tree of the cell `(false, 1, 1)`. -/
noncomputable def coverTree62 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate99)

/-- The tree of the cell `(false, 1, 2)`. -/
noncomputable def coverTree63 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate111)

/-- The tree of the cell `(false, 1, 3)`. -/
noncomputable def coverTree64 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate115)

/-- The cells of chunk 1 with their trees. -/
noncomputable def chunk1 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 0, 20), coverTree45),
    ((false, 0, 21), coverTree48),
    ((false, 0, 22), coverTree50),
    ((false, 0, 23), coverTree51),
    ((false, 0, 24), coverTree52),
    ((false, 0, 25), coverTree53),
    ((false, 0, 26), coverTree54),
    ((false, 0, 27), coverTree55),
    ((false, 0, 28), coverTree56),
    ((false, 0, 29), coverTree57),
    ((false, 0, 30), coverTree58),
    ((false, 0, 31), coverTree59),
    ((false, 0, 32), coverTree60),
    ((false, 1, 0), coverTree61),
    ((false, 1, 1), coverTree62),
    ((false, 1, 2), coverTree63),
    ((false, 1, 3), coverTree64)]

theorem chunk1_ok : chunk1.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
