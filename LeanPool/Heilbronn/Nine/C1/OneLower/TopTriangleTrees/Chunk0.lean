/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block6

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 0 (generated)

36 cells, 2561 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 0, 1)`. -/
noncomputable def coverTree3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate773)

/-- The tree of the cell `(0, 0, 2)`. -/
noncomputable def coverTree6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate774)

/-- The tree of the cell `(0, 0, 5)`. -/
noncomputable def coverTree8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate775)

/-- The tree of the cell `(0, 0, 6)`. -/
noncomputable def coverTree10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate776)

/-- The tree of the cell `(0, 0, 7)`. -/
noncomputable def coverTree11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate777)

/-- The tree of the cell `(0, 0, 8)`. -/
noncomputable def coverTree12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate778)

/-- The tree of the cell `(0, 0, 9)`. -/
noncomputable def coverTree13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate779)

/-- The tree of the cell `(0, 0, 10)`. -/
noncomputable def coverTree14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate765)

/-- The tree of the cell `(0, 0, 11)`. -/
noncomputable def coverTree15 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate766)

/-- The tree of the cell `(0, 0, 12)`. -/
noncomputable def coverTree16 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate767)

/-- The tree of the cell `(0, 0, 13)`. -/
noncomputable def coverTree17 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate768)

/-- The tree of the cell `(0, 0, 14)`. -/
noncomputable def coverTree18 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate769)

/-- The tree of the cell `(0, 0, 15)`. -/
noncomputable def coverTree19 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate770)

/-- The tree of the cell `(0, 0, 16)`. -/
noncomputable def coverTree20 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate771)

/-- The tree of the cell `(0, 0, 17)`. -/
noncomputable def coverTree21 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate772)

/-- The tree of the cell `(0, 1, 0)`. -/
noncomputable def coverTree22 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate780)

/-- The tree of the cell `(0, 1, 3)`. -/
noncomputable def coverTree23 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate792)

/-- The tree of the cell `(0, 1, 4)`. -/
noncomputable def coverTree24 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate793)

/-- The tree of the cell `(0, 1, 9)`. -/
noncomputable def coverTree25 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate794)

/-- The tree of the cell `(0, 1, 10)`. -/
noncomputable def coverTree26 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate781)

/-- The tree of the cell `(0, 1, 11)`. -/
noncomputable def coverTree27 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate782)

/-- The tree of the cell `(0, 1, 12)`. -/
noncomputable def coverTree28 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate783)

/-- The tree of the cell `(0, 1, 13)`. -/
noncomputable def coverTree29 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate784)

/-- The tree of the cell `(0, 1, 14)`. -/
noncomputable def coverTree30 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 3 6 7) [.node (.tri 4 6 8) [.cert (certificate785), .cert (certificate787)], .node
    (.tri 4 6 8) [.cert (certificate786), .cert (certificate788)]]

/-- The tree of the cell `(0, 1, 15)`. -/
noncomputable def coverTree31 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate789)

/-- The tree of the cell `(0, 1, 16)`. -/
noncomputable def coverTree32 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate790)

/-- The tree of the cell `(0, 1, 17)`. -/
noncomputable def coverTree33 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate791)

/-- The tree of the cell `(0, 2, 0)`. -/
noncomputable def coverTree34 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate795)

/-- The tree of the cell `(0, 2, 1)`. -/
noncomputable def coverTree35 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate802)

/-- The tree of the cell `(0, 2, 2)`. -/
noncomputable def coverTree36 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate803)

/-- The tree of the cell `(0, 2, 3)`. -/
noncomputable def coverTree37 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate804)

/-- The tree of the cell `(0, 2, 4)`. -/
noncomputable def coverTree38 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate805)

/-- The tree of the cell `(0, 2, 5)`. -/
noncomputable def coverTree39 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate806)

/-- The tree of the cell `(0, 2, 6)`. -/
noncomputable def coverTree40 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate807)

/-- The tree of the cell `(0, 2, 7)`. -/
noncomputable def coverTree41 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate808)

/-- The tree of the cell `(0, 2, 8)`. -/
noncomputable def coverTree42 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate809)

/-- The cells of chunk 0 with their trees. -/
noncomputable def chunk0 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((0, 0, 1), coverTree3),
    ((0, 0, 2), coverTree6),
    ((0, 0, 5), coverTree8),
    ((0, 0, 6), coverTree10),
    ((0, 0, 7), coverTree11),
    ((0, 0, 8), coverTree12),
    ((0, 0, 9), coverTree13),
    ((0, 0, 10), coverTree14),
    ((0, 0, 11), coverTree15),
    ((0, 0, 12), coverTree16),
    ((0, 0, 13), coverTree17),
    ((0, 0, 14), coverTree18),
    ((0, 0, 15), coverTree19),
    ((0, 0, 16), coverTree20),
    ((0, 0, 17), coverTree21),
    ((0, 1, 0), coverTree22),
    ((0, 1, 3), coverTree23),
    ((0, 1, 4), coverTree24),
    ((0, 1, 9), coverTree25),
    ((0, 1, 10), coverTree26),
    ((0, 1, 11), coverTree27),
    ((0, 1, 12), coverTree28),
    ((0, 1, 13), coverTree29),
    ((0, 1, 14), coverTree30),
    ((0, 1, 15), coverTree31),
    ((0, 1, 16), coverTree32),
    ((0, 1, 17), coverTree33),
    ((0, 2, 0), coverTree34),
    ((0, 2, 1), coverTree35),
    ((0, 2, 2), coverTree36),
    ((0, 2, 3), coverTree37),
    ((0, 2, 4), coverTree38),
    ((0, 2, 5), coverTree39),
    ((0, 2, 6), coverTree40),
    ((0, 2, 7), coverTree41),
    ((0, 2, 8), coverTree42)]

theorem chunk0_ok : chunk0.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
