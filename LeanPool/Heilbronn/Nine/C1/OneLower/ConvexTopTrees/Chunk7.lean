/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree7_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate188)

/-- The tree of the cell `(false, 3, 8)`. -/
noncomputable def tree7_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate189)

/-- The tree of the cell `(false, 3, 9)`. -/
noncomputable def tree7_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 2 7 8) [.cert (certificate190), .cert (certificate191)]

/-- The tree of the cell `(false, 3, 10)`. -/
noncomputable def tree7_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate156)

/-- The tree of the cell `(false, 3, 11)`. -/
noncomputable def tree7_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate157)

/-- The tree of the cell `(false, 3, 12)`. -/
noncomputable def tree7_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate158)

/-- The tree of the cell `(false, 3, 13)`. -/
noncomputable def tree7_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate159)

/-- The tree of the cell `(false, 3, 14)`. -/
noncomputable def tree7_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate160)

/-- The tree of the cell `(false, 3, 15)`. -/
noncomputable def tree7_8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate161)

/-- The tree of the cell `(false, 3, 16)`. -/
noncomputable def tree7_9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate162)

/-- The cells of chunk 7 with their trees. -/
noncomputable def chunk7 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 3, 7), tree7_0),
    ((false, 3, 8), tree7_1),
    ((false, 3, 9), tree7_2),
    ((false, 3, 10), tree7_3),
    ((false, 3, 11), tree7_4),
    ((false, 3, 12), tree7_5),
    ((false, 3, 13), tree7_6),
    ((false, 3, 14), tree7_7),
    ((false, 3, 15), tree7_8),
    ((false, 3, 16), tree7_9)]

theorem chunk7_ok : chunk7.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
