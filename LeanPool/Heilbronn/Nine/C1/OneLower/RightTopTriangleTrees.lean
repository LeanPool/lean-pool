/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block5

public import LeanPool.Heilbronn.Nine.C1.OneLower.RightTopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # The 25 right-top-triangle cells

Kernel checks of the certificates (1547 terms over the 25 cells, each certificate converted to the
atoms of its cell). -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerRightTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The certificate of the cell (0, 0). -/
noncomputable def tree00 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate382)

/-- The certificate of the cell (0, 1). -/
noncomputable def tree01 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate383)

/-- The certificate of the cell (0, 2). -/
noncomputable def tree02 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate384)

/-- The certificate of the cell (0, 3). -/
noncomputable def tree03 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate385)

/-- The certificate of the cell (0, 4). -/
noncomputable def tree04 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate386)

/-- The certificate of the cell (1, 0). -/
noncomputable def tree10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate387)

/-- The certificate of the cell (1, 1). -/
noncomputable def tree11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate388)

/-- The certificate of the cell (1, 2). -/
noncomputable def tree12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate389)

/-- The certificate of the cell (1, 3). -/
noncomputable def tree13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate390)

/-- The certificate of the cell (1, 4). -/
noncomputable def tree14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate391)

/-- The certificate of the cell (2, 0). -/
noncomputable def tree20 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate392)

/-- The certificate of the cell (2, 1). -/
noncomputable def tree21 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate393)

/-- The certificate of the cell (2, 2). -/
noncomputable def tree22 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate394)

/-- The certificate of the cell (2, 3). -/
noncomputable def tree23 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate395)

/-- The certificate of the cell (2, 4). -/
noncomputable def tree24 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate396)

/-- The certificate of the cell (3, 0). -/
noncomputable def tree30 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate397)

/-- The certificate of the cell (3, 1). -/
noncomputable def tree31 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate398)

/-- The certificate of the cell (3, 2). -/
noncomputable def tree32 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate399)

/-- The certificate of the cell (3, 3). -/
noncomputable def tree33 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate400)

/-- The certificate of the cell (3, 4). -/
noncomputable def tree34 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate401)

/-- The certificate of the cell (4, 0). -/
noncomputable def tree40 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate402)

/-- The certificate of the cell (4, 1). -/
noncomputable def tree41 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate403)

/-- The certificate of the cell (4, 2). -/
noncomputable def tree42 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate404)

/-- The certificate of the cell (4, 3). -/
noncomputable def tree43 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate405)

/-- The certificate of the cell (4, 4). -/
noncomputable def tree44 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate406)

/-- All the cells with their trees. -/
noncomputable def allCases : List ((ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((0, 0), tree00),
    ((0, 1), tree01),
    ((0, 2), tree02),
    ((0, 3), tree03),
    ((0, 4), tree04),
    ((1, 0), tree10),
    ((1, 1), tree11),
    ((1, 2), tree12),
    ((1, 3), tree13),
    ((1, 4), tree14),
    ((2, 0), tree20),
    ((2, 1), tree21),
    ((2, 2), tree22),
    ((2, 3), tree23),
    ((2, 4), tree24),
    ((3, 0), tree30),
    ((3, 1), tree31),
    ((3, 2), tree32),
    ((3, 3), tree33),
    ((3, 4), tree34),
    ((4, 0), tree40),
    ((4, 1), tree41),
    ((4, 2), tree42),
    ((4, 3), tree43),
    ((4, 4), tree44)]

theorem allCases_ok : allCases.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  tree_decide

theorem allCases_keys : allCases.map Prod.fst = (List.range 5).flatMap fun i => (List.range 5).map
    fun j => (i, j) := by
  decide +kernel

end Heilbronn.Nine.C1OneLowerRightTopTriangle.Model
