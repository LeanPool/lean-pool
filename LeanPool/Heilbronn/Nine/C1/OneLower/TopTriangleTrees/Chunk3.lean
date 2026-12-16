/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block6
public import LeanPool.Heilbronn.Nine.CertificateData.Block7

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 3 (generated)

28 cells, 2503 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(1, 1, 14)`. -/
noncomputable def coverTree120 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate862)

/-- The tree of the cell `(1, 1, 15)`. -/
noncomputable def coverTree121 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate863)

/-- The tree of the cell `(1, 1, 16)`. -/
noncomputable def coverTree122 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate864)

/-- The tree of the cell `(1, 1, 17)`. -/
noncomputable def coverTree123 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate865)

/-- The tree of the cell `(1, 2, 0)`. -/
noncomputable def coverTree124 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate867)

/-- The tree of the cell `(1, 2, 1)`. -/
noncomputable def coverTree125 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate877)

/-- The tree of the cell `(1, 2, 2)`. -/
noncomputable def coverTree126 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate878)

/-- The tree of the cell `(1, 2, 3)`. -/
noncomputable def coverTree127 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate879)

/-- The tree of the cell `(1, 2, 4)`. -/
noncomputable def coverTree128 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate880)

/-- The tree of the cell `(1, 2, 5)`. -/
noncomputable def coverTree129 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate881)

/-- The tree of the cell `(1, 2, 6)`. -/
noncomputable def coverTree130 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate882)

/-- The tree of the cell `(1, 2, 7)`. -/
noncomputable def coverTree131 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate883)

/-- The tree of the cell `(1, 2, 8)`. -/
noncomputable def coverTree132 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate884)

/-- The tree of the cell `(1, 2, 10)`. -/
noncomputable def coverTree133 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate868)

/-- The tree of the cell `(1, 2, 11)`. -/
noncomputable def coverTree134 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate869)

/-- The tree of the cell `(1, 2, 13)`. -/
noncomputable def coverTree135 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 0 7 8) [.node (.tri 4 6 8) [.cert (certificate870), .cert (certificate872)], .node
    (.tri 4 6 8) [.cert (certificate871), .cert (certificate873)]]

/-- The tree of the cell `(1, 2, 14)`. -/
noncomputable def coverTree136 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate874)

/-- The tree of the cell `(1, 2, 16)`. -/
noncomputable def coverTree137 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate875)

/-- The tree of the cell `(1, 2, 17)`. -/
noncomputable def coverTree138 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate876)

/-- The tree of the cell `(1, 3, 0)`. -/
noncomputable def coverTree139 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate885)

/-- The tree of the cell `(1, 3, 1)`. -/
noncomputable def coverTree140 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate894)

/-- The tree of the cell `(1, 3, 2)`. -/
noncomputable def coverTree141 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate895)

/-- The tree of the cell `(1, 3, 3)`. -/
noncomputable def coverTree142 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate896)

/-- The tree of the cell `(1, 3, 4)`. -/
noncomputable def coverTree143 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate897)

/-- The tree of the cell `(1, 3, 5)`. -/
noncomputable def coverTree144 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate898)

/-- The tree of the cell `(1, 3, 6)`. -/
noncomputable def coverTree145 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate899)

/-- The tree of the cell `(1, 3, 7)`. -/
noncomputable def coverTree146 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate900)

/-- The tree of the cell `(1, 3, 8)`. -/
noncomputable def coverTree147 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate901)

/-- The cells of chunk 3 with their trees. -/
noncomputable def chunk3 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((1, 1, 14), coverTree120),
    ((1, 1, 15), coverTree121),
    ((1, 1, 16), coverTree122),
    ((1, 1, 17), coverTree123),
    ((1, 2, 0), coverTree124),
    ((1, 2, 1), coverTree125),
    ((1, 2, 2), coverTree126),
    ((1, 2, 3), coverTree127),
    ((1, 2, 4), coverTree128),
    ((1, 2, 5), coverTree129),
    ((1, 2, 6), coverTree130),
    ((1, 2, 7), coverTree131),
    ((1, 2, 8), coverTree132),
    ((1, 2, 10), coverTree133),
    ((1, 2, 11), coverTree134),
    ((1, 2, 13), coverTree135),
    ((1, 2, 14), coverTree136),
    ((1, 2, 16), coverTree137),
    ((1, 2, 17), coverTree138),
    ((1, 3, 0), coverTree139),
    ((1, 3, 1), coverTree140),
    ((1, 3, 2), coverTree141),
    ((1, 3, 3), coverTree142),
    ((1, 3, 4), coverTree143),
    ((1, 3, 5), coverTree144),
    ((1, 3, 6), coverTree145),
    ((1, 3, 7), coverTree146),
    ((1, 3, 8), coverTree147)]

theorem chunk3_ok : chunk3.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
