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

/-! # Convex-top one-lower cover, chunk 2 (generated)

15 cells, 2287 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 1, 4)`. -/
noncomputable def coverTree88 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate116)

/-- The tree of the cell `(false, 1, 5)`. -/
noncomputable def coverTree89 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate117)

/-- The tree of the cell `(false, 1, 6)`. -/
noncomputable def coverTree90 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate118)

/-- The tree of the cell `(false, 1, 7)`. -/
noncomputable def coverTree91 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate119)

/-- The tree of the cell `(false, 1, 8)`. -/
noncomputable def coverTree92 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate120)

/-- The tree of the cell `(false, 1, 9)`. -/
noncomputable def coverTree93 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate121)

/-- The tree of the cell `(false, 1, 10)`. -/
noncomputable def coverTree94 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate86)

/-- The tree of the cell `(false, 1, 11)`. -/
noncomputable def coverTree95 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate87)

/-- The tree of the cell `(false, 1, 12)`. -/
noncomputable def coverTree96 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate88)

/-- The tree of the cell `(false, 1, 13)`. -/
noncomputable def coverTree97 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate89)

/-- The tree of the cell `(false, 1, 14)`. -/
noncomputable def coverTree98 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate90)

/-- The tree of the cell `(false, 1, 15)`. -/
noncomputable def coverTree99 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate91)

/-- The tree of the cell `(false, 1, 16)`. -/
noncomputable def coverTree100 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate92)

/-- The tree of the cell `(false, 1, 17)`. -/
noncomputable def coverTree101 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate93)

/-- The tree of the cell `(false, 1, 18)`. -/
noncomputable def coverTree102 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate94)

/-- The cells of chunk 2 with their trees. -/
noncomputable def chunk2 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 1, 4), coverTree88),
    ((false, 1, 5), coverTree89),
    ((false, 1, 6), coverTree90),
    ((false, 1, 7), coverTree91),
    ((false, 1, 8), coverTree92),
    ((false, 1, 9), coverTree93),
    ((false, 1, 10), coverTree94),
    ((false, 1, 11), coverTree95),
    ((false, 1, 12), coverTree96),
    ((false, 1, 13), coverTree97),
    ((false, 1, 14), coverTree98),
    ((false, 1, 15), coverTree99),
    ((false, 1, 16), coverTree100),
    ((false, 1, 17), coverTree101),
    ((false, 1, 18), coverTree102)]

theorem chunk2_ok : chunk2.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
