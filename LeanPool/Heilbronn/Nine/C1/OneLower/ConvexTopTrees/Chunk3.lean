/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree3_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 4 7 8) [.node (.tri 5 7 8) [.cert (certificate95), .cert (certificate97)], .node
    (.tri 5 7 8) [.cert (certificate96), .cert (certificate98)]]

/-- The tree of the cell `(false, 1, 20)`. -/
noncomputable def tree3_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate100)

/-- The tree of the cell `(false, 1, 21)`. -/
noncomputable def tree3_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate101)

/-- The tree of the cell `(false, 1, 22)`. -/
noncomputable def tree3_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate102)

/-- The tree of the cell `(false, 1, 23)`. -/
noncomputable def tree3_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate103)

/-- The tree of the cell `(false, 1, 24)`. -/
noncomputable def tree3_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate104)

/-- The tree of the cell `(false, 1, 25)`. -/
noncomputable def tree3_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate105)

/-- The tree of the cell `(false, 1, 26)`. -/
noncomputable def tree3_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate106)

/-- The cells of chunk 3 with their trees. -/
noncomputable def chunk3 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 1, 19), tree3_0),
    ((false, 1, 20), tree3_1),
    ((false, 1, 21), tree3_2),
    ((false, 1, 22), tree3_3),
    ((false, 1, 23), tree3_4),
    ((false, 1, 24), tree3_5),
    ((false, 1, 25), tree3_6),
    ((false, 1, 26), tree3_7)]

theorem chunk3_ok : chunk3.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
