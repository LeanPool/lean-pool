/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block7

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 4 (generated)

28 cells, 2508 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(1, 3, 9)`. -/
noncomputable def coverTree150 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate902)

/-- The tree of the cell `(1, 3, 10)`. -/
noncomputable def coverTree151 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate886)

/-- The tree of the cell `(1, 3, 11)`. -/
noncomputable def coverTree152 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate887)

/-- The tree of the cell `(1, 3, 12)`. -/
noncomputable def coverTree153 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate888)

/-- The tree of the cell `(1, 3, 13)`. -/
noncomputable def coverTree154 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate889)

/-- The tree of the cell `(1, 3, 14)`. -/
noncomputable def coverTree155 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate890)

/-- The tree of the cell `(1, 3, 15)`. -/
noncomputable def coverTree156 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate891)

/-- The tree of the cell `(1, 3, 16)`. -/
noncomputable def coverTree157 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate892)

/-- The tree of the cell `(1, 3, 17)`. -/
noncomputable def coverTree158 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate893)

/-- The tree of the cell `(2, 0, 1)`. -/
noncomputable def coverTree159 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate911)

/-- The tree of the cell `(2, 0, 2)`. -/
noncomputable def coverTree160 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate912)

/-- The tree of the cell `(2, 0, 5)`. -/
noncomputable def coverTree161 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate913)

/-- The tree of the cell `(2, 0, 6)`. -/
noncomputable def coverTree162 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 0 7 8) [.node (.tri 2 6 8) [.cert (certificate914), .cert (certificate916)], .node
    (.tri 2 6 8) [.cert (certificate915), .cert (certificate917)]]

/-- The tree of the cell `(2, 0, 7)`. -/
noncomputable def coverTree163 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate918)

/-- The tree of the cell `(2, 0, 8)`. -/
noncomputable def coverTree164 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate919)

/-- The tree of the cell `(2, 0, 9)`. -/
noncomputable def coverTree165 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate920)

/-- The tree of the cell `(2, 0, 10)`. -/
noncomputable def coverTree166 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate903)

/-- The tree of the cell `(2, 0, 11)`. -/
noncomputable def coverTree167 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate904)

/-- The tree of the cell `(2, 0, 12)`. -/
noncomputable def coverTree168 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate905)

/-- The tree of the cell `(2, 0, 13)`. -/
noncomputable def coverTree169 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate906)

/-- The tree of the cell `(2, 0, 14)`. -/
noncomputable def coverTree170 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate907)

/-- The tree of the cell `(2, 0, 15)`. -/
noncomputable def coverTree171 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate908)

/-- The tree of the cell `(2, 0, 16)`. -/
noncomputable def coverTree172 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate909)

/-- The tree of the cell `(2, 0, 17)`. -/
noncomputable def coverTree173 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate910)

/-- The tree of the cell `(2, 1, 0)`. -/
noncomputable def coverTree174 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate921)

/-- The tree of the cell `(2, 1, 1)`. -/
noncomputable def coverTree175 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate930)

/-- The tree of the cell `(2, 1, 2)`. -/
noncomputable def coverTree176 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate931)

/-- The tree of the cell `(2, 1, 3)`. -/
noncomputable def coverTree177 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate932)

/-- The cells of chunk 4 with their trees. -/
noncomputable def chunk4 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((1, 3, 9), coverTree150),
    ((1, 3, 10), coverTree151),
    ((1, 3, 11), coverTree152),
    ((1, 3, 12), coverTree153),
    ((1, 3, 13), coverTree154),
    ((1, 3, 14), coverTree155),
    ((1, 3, 15), coverTree156),
    ((1, 3, 16), coverTree157),
    ((1, 3, 17), coverTree158),
    ((2, 0, 1), coverTree159),
    ((2, 0, 2), coverTree160),
    ((2, 0, 5), coverTree161),
    ((2, 0, 6), coverTree162),
    ((2, 0, 7), coverTree163),
    ((2, 0, 8), coverTree164),
    ((2, 0, 9), coverTree165),
    ((2, 0, 10), coverTree166),
    ((2, 0, 11), coverTree167),
    ((2, 0, 12), coverTree168),
    ((2, 0, 13), coverTree169),
    ((2, 0, 14), coverTree170),
    ((2, 0, 15), coverTree171),
    ((2, 0, 16), coverTree172),
    ((2, 0, 17), coverTree173),
    ((2, 1, 0), coverTree174),
    ((2, 1, 1), coverTree175),
    ((2, 1, 2), coverTree176),
    ((2, 1, 3), coverTree177)]

theorem chunk4_ok : chunk4.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
