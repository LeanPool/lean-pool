/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block2

public import LeanPool.Heilbronn.Nine.C1.OneLower.ConvexTopModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex-top one-lower cover, chunk 5 (generated)

15 cells, 2448 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 2, 9)`. -/
noncomputable def tree5_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate154)

/-- The tree of the cell `(false, 2, 10)`. -/
noncomputable def tree5_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate123)

/-- The tree of the cell `(false, 2, 11)`. -/
noncomputable def tree5_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate124)

/-- The tree of the cell `(false, 2, 12)`. -/
noncomputable def tree5_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate125)

/-- The tree of the cell `(false, 2, 13)`. -/
noncomputable def tree5_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate126)

/-- The tree of the cell `(false, 2, 14)`. -/
noncomputable def tree5_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate127)

/-- The tree of the cell `(false, 2, 15)`. -/
noncomputable def tree5_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate128)

/-- The tree of the cell `(false, 2, 16)`. -/
noncomputable def tree5_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate129)

/-- The tree of the cell `(false, 2, 17)`. -/
noncomputable def tree5_8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate130)

/-- The tree of the cell `(false, 2, 18)`. -/
noncomputable def tree5_9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate131)

/-- The tree of the cell `(false, 2, 19)`. -/
noncomputable def tree5_10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate132)

/-- The tree of the cell `(false, 2, 20)`. -/
noncomputable def tree5_11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate134)

/-- The tree of the cell `(false, 2, 21)`. -/
noncomputable def tree5_12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate135)

/-- The tree of the cell `(false, 2, 22)`. -/
noncomputable def tree5_13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate136)

/-- The tree of the cell `(false, 2, 23)`. -/
noncomputable def tree5_14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate137)

/-- The cells of chunk 5 with their trees. -/
noncomputable def chunk5 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 2, 9), tree5_0),
    ((false, 2, 10), tree5_1),
    ((false, 2, 11), tree5_2),
    ((false, 2, 12), tree5_3),
    ((false, 2, 13), tree5_4),
    ((false, 2, 14), tree5_5),
    ((false, 2, 15), tree5_6),
    ((false, 2, 16), tree5_7),
    ((false, 2, 17), tree5_8),
    ((false, 2, 18), tree5_9),
    ((false, 2, 19), tree5_10),
    ((false, 2, 20), tree5_11),
    ((false, 2, 21), tree5_12),
    ((false, 2, 22), tree5_13),
    ((false, 2, 23), tree5_14)]

theorem chunk5_ok : chunk5.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
