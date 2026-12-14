/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block6

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 1 (generated)

38 cells, 2594 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 2, 10)`. -/
noncomputable def tree1_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate796)

/-- The tree of the cell `(0, 2, 11)`. -/
noncomputable def tree1_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate797)

/-- The tree of the cell `(0, 2, 13)`. -/
noncomputable def tree1_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate798)

/-- The tree of the cell `(0, 2, 14)`. -/
noncomputable def tree1_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate799)

/-- The tree of the cell `(0, 2, 16)`. -/
noncomputable def tree1_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate800)

/-- The tree of the cell `(0, 2, 17)`. -/
noncomputable def tree1_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate801)

/-- The tree of the cell `(0, 3, 0)`. -/
noncomputable def tree1_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate810)

/-- The tree of the cell `(0, 3, 1)`. -/
noncomputable def tree1_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate819)

/-- The tree of the cell `(0, 3, 2)`. -/
noncomputable def tree1_8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate820)

/-- The tree of the cell `(0, 3, 3)`. -/
noncomputable def tree1_9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate821)

/-- The tree of the cell `(0, 3, 4)`. -/
noncomputable def tree1_10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate822)

/-- The tree of the cell `(0, 3, 5)`. -/
noncomputable def tree1_11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate823)

/-- The tree of the cell `(0, 3, 6)`. -/
noncomputable def tree1_12 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 1 7 8) [.node (.tri 3 6 8) [.cert (certificate824), .cert (certificate826)], .node
    (.tri 3 6 8) [.cert (certificate825), .cert (certificate827)]]

/-- The tree of the cell `(0, 3, 7)`. -/
noncomputable def tree1_13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate828)

/-- The tree of the cell `(0, 3, 8)`. -/
noncomputable def tree1_14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate829)

/-- The tree of the cell `(0, 3, 9)`. -/
noncomputable def tree1_15 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate830)

/-- The tree of the cell `(0, 3, 10)`. -/
noncomputable def tree1_16 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate811)

/-- The tree of the cell `(0, 3, 11)`. -/
noncomputable def tree1_17 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate812)

/-- The tree of the cell `(0, 3, 12)`. -/
noncomputable def tree1_18 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate813)

/-- The tree of the cell `(0, 3, 13)`. -/
noncomputable def tree1_19 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate814)

/-- The tree of the cell `(0, 3, 14)`. -/
noncomputable def tree1_20 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate815)

/-- The tree of the cell `(0, 3, 15)`. -/
noncomputable def tree1_21 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate816)

/-- The tree of the cell `(0, 3, 16)`. -/
noncomputable def tree1_22 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate817)

/-- The tree of the cell `(0, 3, 17)`. -/
noncomputable def tree1_23 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate818)

/-- The tree of the cell `(1, 0, 1)`. -/
noncomputable def tree1_24 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate839)

/-- The tree of the cell `(1, 0, 2)`. -/
noncomputable def tree1_25 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate840)

/-- The tree of the cell `(1, 0, 9)`. -/
noncomputable def tree1_26 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate841)

/-- The tree of the cell `(1, 0, 10)`. -/
noncomputable def tree1_27 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate831)

/-- The tree of the cell `(1, 0, 11)`. -/
noncomputable def tree1_28 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate832)

/-- The tree of the cell `(1, 0, 12)`. -/
noncomputable def tree1_29 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate833)

/-- The tree of the cell `(1, 0, 13)`. -/
noncomputable def tree1_30 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate834)

/-- The tree of the cell `(1, 0, 14)`. -/
noncomputable def tree1_31 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate835)

/-- The tree of the cell `(1, 0, 15)`. -/
noncomputable def tree1_32 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate836)

/-- The tree of the cell `(1, 0, 16)`. -/
noncomputable def tree1_33 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate837)

/-- The tree of the cell `(1, 0, 17)`. -/
noncomputable def tree1_34 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate838)

/-- The tree of the cell `(1, 1, 0)`. -/
noncomputable def tree1_35 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate842)

/-- The tree of the cell `(1, 1, 9)`. -/
noncomputable def tree1_36 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate866)

/-- The tree of the cell `(1, 1, 10)`. -/
noncomputable def tree1_37 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate843)

/-- The cells of chunk 1 with their trees. -/
noncomputable def chunk1 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((0, 2, 10), tree1_0),
    ((0, 2, 11), tree1_1),
    ((0, 2, 13), tree1_2),
    ((0, 2, 14), tree1_3),
    ((0, 2, 16), tree1_4),
    ((0, 2, 17), tree1_5),
    ((0, 3, 0), tree1_6),
    ((0, 3, 1), tree1_7),
    ((0, 3, 2), tree1_8),
    ((0, 3, 3), tree1_9),
    ((0, 3, 4), tree1_10),
    ((0, 3, 5), tree1_11),
    ((0, 3, 6), tree1_12),
    ((0, 3, 7), tree1_13),
    ((0, 3, 8), tree1_14),
    ((0, 3, 9), tree1_15),
    ((0, 3, 10), tree1_16),
    ((0, 3, 11), tree1_17),
    ((0, 3, 12), tree1_18),
    ((0, 3, 13), tree1_19),
    ((0, 3, 14), tree1_20),
    ((0, 3, 15), tree1_21),
    ((0, 3, 16), tree1_22),
    ((0, 3, 17), tree1_23),
    ((1, 0, 1), tree1_24),
    ((1, 0, 2), tree1_25),
    ((1, 0, 9), tree1_26),
    ((1, 0, 10), tree1_27),
    ((1, 0, 11), tree1_28),
    ((1, 0, 12), tree1_29),
    ((1, 0, 13), tree1_30),
    ((1, 0, 14), tree1_31),
    ((1, 0, 15), tree1_32),
    ((1, 0, 16), tree1_33),
    ((1, 0, 17), tree1_34),
    ((1, 1, 0), tree1_35),
    ((1, 1, 9), tree1_36),
    ((1, 1, 10), tree1_37)]

theorem chunk1_ok : chunk1.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
