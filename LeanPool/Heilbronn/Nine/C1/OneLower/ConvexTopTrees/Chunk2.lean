/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree2_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate116)

/-- The tree of the cell `(false, 1, 5)`. -/
noncomputable def tree2_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate117)

/-- The tree of the cell `(false, 1, 6)`. -/
noncomputable def tree2_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate118)

/-- The tree of the cell `(false, 1, 7)`. -/
noncomputable def tree2_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate119)

/-- The tree of the cell `(false, 1, 8)`. -/
noncomputable def tree2_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate120)

/-- The tree of the cell `(false, 1, 9)`. -/
noncomputable def tree2_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate121)

/-- The tree of the cell `(false, 1, 10)`. -/
noncomputable def tree2_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate86)

/-- The tree of the cell `(false, 1, 11)`. -/
noncomputable def tree2_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate87)

/-- The tree of the cell `(false, 1, 12)`. -/
noncomputable def tree2_8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate88)

/-- The tree of the cell `(false, 1, 13)`. -/
noncomputable def tree2_9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate89)

/-- The tree of the cell `(false, 1, 14)`. -/
noncomputable def tree2_10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate90)

/-- The tree of the cell `(false, 1, 15)`. -/
noncomputable def tree2_11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate91)

/-- The tree of the cell `(false, 1, 16)`. -/
noncomputable def tree2_12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate92)

/-- The tree of the cell `(false, 1, 17)`. -/
noncomputable def tree2_13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate93)

/-- The tree of the cell `(false, 1, 18)`. -/
noncomputable def tree2_14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate94)

/-- The cells of chunk 2 with their trees. -/
noncomputable def chunk2 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 1, 4), tree2_0),
    ((false, 1, 5), tree2_1),
    ((false, 1, 6), tree2_2),
    ((false, 1, 7), tree2_3),
    ((false, 1, 8), tree2_4),
    ((false, 1, 9), tree2_5),
    ((false, 1, 10), tree2_6),
    ((false, 1, 11), tree2_7),
    ((false, 1, 12), tree2_8),
    ((false, 1, 13), tree2_9),
    ((false, 1, 14), tree2_10),
    ((false, 1, 15), tree2_11),
    ((false, 1, 16), tree2_12),
    ((false, 1, 17), tree2_13),
    ((false, 1, 18), tree2_14)]

theorem chunk2_ok : chunk2.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
