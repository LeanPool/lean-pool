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

/-! # Convex-top one-lower cover, chunk 5 (generated)

15 cells, 2448 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 2, 9)`. -/
noncomputable def coverTree182 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate154)

/-- The tree of the cell `(false, 2, 10)`. -/
noncomputable def coverTree183 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate123)

/-- The tree of the cell `(false, 2, 11)`. -/
noncomputable def coverTree184 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate124)

/-- The tree of the cell `(false, 2, 12)`. -/
noncomputable def coverTree185 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate125)

/-- The tree of the cell `(false, 2, 13)`. -/
noncomputable def coverTree186 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate126)

/-- The tree of the cell `(false, 2, 14)`. -/
noncomputable def coverTree187 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate127)

/-- The tree of the cell `(false, 2, 15)`. -/
noncomputable def coverTree188 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate128)

/-- The tree of the cell `(false, 2, 16)`. -/
noncomputable def coverTree189 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate129)

/-- The tree of the cell `(false, 2, 17)`. -/
noncomputable def coverTree190 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate130)

/-- The tree of the cell `(false, 2, 18)`. -/
noncomputable def coverTree191 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate131)

/-- The tree of the cell `(false, 2, 19)`. -/
noncomputable def coverTree192 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate132)

/-- The tree of the cell `(false, 2, 20)`. -/
noncomputable def coverTree193 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate134)

/-- The tree of the cell `(false, 2, 21)`. -/
noncomputable def coverTree194 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate135)

/-- The tree of the cell `(false, 2, 22)`. -/
noncomputable def coverTree195 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate136)

/-- The tree of the cell `(false, 2, 23)`. -/
noncomputable def coverTree196 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate137)

/-- The cells of chunk 5 with their trees. -/
noncomputable def chunk5 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 2, 9), coverTree182),
    ((false, 2, 10), coverTree183),
    ((false, 2, 11), coverTree184),
    ((false, 2, 12), coverTree185),
    ((false, 2, 13), coverTree186),
    ((false, 2, 14), coverTree187),
    ((false, 2, 15), coverTree188),
    ((false, 2, 16), coverTree189),
    ((false, 2, 17), coverTree190),
    ((false, 2, 18), coverTree191),
    ((false, 2, 19), coverTree192),
    ((false, 2, 20), coverTree193),
    ((false, 2, 21), coverTree194),
    ((false, 2, 22), coverTree195),
    ((false, 2, 23), coverTree196)]

theorem chunk5_ok : chunk5.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
