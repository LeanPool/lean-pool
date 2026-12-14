/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree0_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate773)

/-- The tree of the cell `(0, 0, 2)`. -/
noncomputable def tree0_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate774)

/-- The tree of the cell `(0, 0, 5)`. -/
noncomputable def tree0_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate775)

/-- The tree of the cell `(0, 0, 6)`. -/
noncomputable def tree0_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate776)

/-- The tree of the cell `(0, 0, 7)`. -/
noncomputable def tree0_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate777)

/-- The tree of the cell `(0, 0, 8)`. -/
noncomputable def tree0_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate778)

/-- The tree of the cell `(0, 0, 9)`. -/
noncomputable def tree0_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate779)

/-- The tree of the cell `(0, 0, 10)`. -/
noncomputable def tree0_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate765)

/-- The tree of the cell `(0, 0, 11)`. -/
noncomputable def tree0_8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate766)

/-- The tree of the cell `(0, 0, 12)`. -/
noncomputable def tree0_9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate767)

/-- The tree of the cell `(0, 0, 13)`. -/
noncomputable def tree0_10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate768)

/-- The tree of the cell `(0, 0, 14)`. -/
noncomputable def tree0_11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate769)

/-- The tree of the cell `(0, 0, 15)`. -/
noncomputable def tree0_12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate770)

/-- The tree of the cell `(0, 0, 16)`. -/
noncomputable def tree0_13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate771)

/-- The tree of the cell `(0, 0, 17)`. -/
noncomputable def tree0_14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate772)

/-- The tree of the cell `(0, 1, 0)`. -/
noncomputable def tree0_15 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate780)

/-- The tree of the cell `(0, 1, 3)`. -/
noncomputable def tree0_16 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate792)

/-- The tree of the cell `(0, 1, 4)`. -/
noncomputable def tree0_17 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate793)

/-- The tree of the cell `(0, 1, 9)`. -/
noncomputable def tree0_18 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate794)

/-- The tree of the cell `(0, 1, 10)`. -/
noncomputable def tree0_19 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate781)

/-- The tree of the cell `(0, 1, 11)`. -/
noncomputable def tree0_20 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate782)

/-- The tree of the cell `(0, 1, 12)`. -/
noncomputable def tree0_21 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate783)

/-- The tree of the cell `(0, 1, 13)`. -/
noncomputable def tree0_22 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate784)

/-- The tree of the cell `(0, 1, 14)`. -/
noncomputable def tree0_23 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 3 6 7) [.node (.tri 4 6 8) [.cert (certificate785), .cert (certificate787)], .node
    (.tri 4 6 8) [.cert (certificate786), .cert (certificate788)]]

/-- The tree of the cell `(0, 1, 15)`. -/
noncomputable def tree0_24 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate789)

/-- The tree of the cell `(0, 1, 16)`. -/
noncomputable def tree0_25 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate790)

/-- The tree of the cell `(0, 1, 17)`. -/
noncomputable def tree0_26 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate791)

/-- The tree of the cell `(0, 2, 0)`. -/
noncomputable def tree0_27 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate795)

/-- The tree of the cell `(0, 2, 1)`. -/
noncomputable def tree0_28 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate802)

/-- The tree of the cell `(0, 2, 2)`. -/
noncomputable def tree0_29 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate803)

/-- The tree of the cell `(0, 2, 3)`. -/
noncomputable def tree0_30 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate804)

/-- The tree of the cell `(0, 2, 4)`. -/
noncomputable def tree0_31 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate805)

/-- The tree of the cell `(0, 2, 5)`. -/
noncomputable def tree0_32 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate806)

/-- The tree of the cell `(0, 2, 6)`. -/
noncomputable def tree0_33 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate807)

/-- The tree of the cell `(0, 2, 7)`. -/
noncomputable def tree0_34 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate808)

/-- The tree of the cell `(0, 2, 8)`. -/
noncomputable def tree0_35 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate809)

/-- The cells of chunk 0 with their trees. -/
noncomputable def chunk0 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((0, 0, 1), tree0_0),
    ((0, 0, 2), tree0_1),
    ((0, 0, 5), tree0_2),
    ((0, 0, 6), tree0_3),
    ((0, 0, 7), tree0_4),
    ((0, 0, 8), tree0_5),
    ((0, 0, 9), tree0_6),
    ((0, 0, 10), tree0_7),
    ((0, 0, 11), tree0_8),
    ((0, 0, 12), tree0_9),
    ((0, 0, 13), tree0_10),
    ((0, 0, 14), tree0_11),
    ((0, 0, 15), tree0_12),
    ((0, 0, 16), tree0_13),
    ((0, 0, 17), tree0_14),
    ((0, 1, 0), tree0_15),
    ((0, 1, 3), tree0_16),
    ((0, 1, 4), tree0_17),
    ((0, 1, 9), tree0_18),
    ((0, 1, 10), tree0_19),
    ((0, 1, 11), tree0_20),
    ((0, 1, 12), tree0_21),
    ((0, 1, 13), tree0_22),
    ((0, 1, 14), tree0_23),
    ((0, 1, 15), tree0_24),
    ((0, 1, 16), tree0_25),
    ((0, 1, 17), tree0_26),
    ((0, 2, 0), tree0_27),
    ((0, 2, 1), tree0_28),
    ((0, 2, 2), tree0_29),
    ((0, 2, 3), tree0_30),
    ((0, 2, 4), tree0_31),
    ((0, 2, 5), tree0_32),
    ((0, 2, 6), tree0_33),
    ((0, 2, 7), tree0_34),
    ((0, 2, 8), tree0_35)]

theorem chunk0_ok : chunk0.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
