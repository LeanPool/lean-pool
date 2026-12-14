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

/-! # Convex-top one-lower cover, chunk 11 (generated)

11 cells, 159 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(true, 3, 9)`. -/
noncomputable def coverTree391 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate42)

/-- The tree of the cell `(true, 4, 0)`. -/
noncomputable def coverTree392 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate43)

/-- The tree of the cell `(true, 4, 1)`. -/
noncomputable def coverTree393 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate44)

/-- The tree of the cell `(true, 4, 2)`. -/
noncomputable def coverTree394 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate45)

/-- The tree of the cell `(true, 4, 3)`. -/
noncomputable def coverTree395 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate46)

/-- The tree of the cell `(true, 4, 4)`. -/
noncomputable def coverTree396 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate47)

/-- The tree of the cell `(true, 4, 5)`. -/
noncomputable def coverTree397 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate48)

/-- The tree of the cell `(true, 4, 6)`. -/
noncomputable def coverTree398 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate49)

/-- The tree of the cell `(true, 4, 7)`. -/
noncomputable def coverTree399 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate50)

/-- The tree of the cell `(true, 4, 8)`. -/
noncomputable def coverTree400 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate51)

/-- The tree of the cell `(true, 4, 9)`. -/
noncomputable def coverTree401 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate52)

/-- The cells of chunk 11 with their trees. -/
noncomputable def chunk11 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((true, 3, 9), coverTree391),
    ((true, 4, 0), coverTree392),
    ((true, 4, 1), coverTree393),
    ((true, 4, 2), coverTree394),
    ((true, 4, 3), coverTree395),
    ((true, 4, 4), coverTree396),
    ((true, 4, 5), coverTree397),
    ((true, 4, 6), coverTree398),
    ((true, 4, 7), coverTree399),
    ((true, 4, 8), coverTree400),
    ((true, 4, 9), coverTree401)]

theorem chunk11_ok : chunk11.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2)
    = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
