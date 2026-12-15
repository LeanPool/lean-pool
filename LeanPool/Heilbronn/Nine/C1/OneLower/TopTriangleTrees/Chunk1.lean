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

/-! # Top-triangle one-lower cover, chunk 1 (generated)

38 cells, 2594 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(0, 2, 10)`. -/
noncomputable def coverTree45 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate796)

/-- The tree of the cell `(0, 2, 11)`. -/
noncomputable def coverTree48 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate797)

/-- The tree of the cell `(0, 2, 13)`. -/
noncomputable def coverTree50 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate798)

/-- The tree of the cell `(0, 2, 14)`. -/
noncomputable def coverTree51 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate799)

/-- The tree of the cell `(0, 2, 16)`. -/
noncomputable def coverTree52 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate800)

/-- The tree of the cell `(0, 2, 17)`. -/
noncomputable def coverTree53 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate801)

/-- The tree of the cell `(0, 3, 0)`. -/
noncomputable def coverTree54 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate810)

/-- The tree of the cell `(0, 3, 1)`. -/
noncomputable def coverTree55 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate819)

/-- The tree of the cell `(0, 3, 2)`. -/
noncomputable def coverTree56 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate820)

/-- The tree of the cell `(0, 3, 3)`. -/
noncomputable def coverTree57 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate821)

/-- The tree of the cell `(0, 3, 4)`. -/
noncomputable def coverTree58 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate822)

/-- The tree of the cell `(0, 3, 5)`. -/
noncomputable def coverTree59 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate823)

/-- The tree of the cell `(0, 3, 6)`. -/
noncomputable def coverTree60 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 1 7 8) [.node (.tri 3 6 8) [.cert (certificate824), .cert (certificate826)], .node
    (.tri 3 6 8) [.cert (certificate825), .cert (certificate827)]]

/-- The tree of the cell `(0, 3, 7)`. -/
noncomputable def coverTree61 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate828)

/-- The tree of the cell `(0, 3, 8)`. -/
noncomputable def coverTree62 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate829)

/-- The tree of the cell `(0, 3, 9)`. -/
noncomputable def coverTree63 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate830)

/-- The tree of the cell `(0, 3, 10)`. -/
noncomputable def coverTree64 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate811)

/-- The tree of the cell `(0, 3, 11)`. -/
noncomputable def coverTree65 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate812)

/-- The tree of the cell `(0, 3, 12)`. -/
noncomputable def coverTree66 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate813)

/-- The tree of the cell `(0, 3, 13)`. -/
noncomputable def coverTree67 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate814)

/-- The tree of the cell `(0, 3, 14)`. -/
noncomputable def coverTree68 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate815)

/-- The tree of the cell `(0, 3, 15)`. -/
noncomputable def coverTree69 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate816)

/-- The tree of the cell `(0, 3, 16)`. -/
noncomputable def coverTree70 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate817)

/-- The tree of the cell `(0, 3, 17)`. -/
noncomputable def coverTree71 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate818)

/-- The tree of the cell `(1, 0, 1)`. -/
noncomputable def coverTree72 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate839)

/-- The tree of the cell `(1, 0, 2)`. -/
noncomputable def coverTree73 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate840)

/-- The tree of the cell `(1, 0, 9)`. -/
noncomputable def coverTree74 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate841)

/-- The tree of the cell `(1, 0, 10)`. -/
noncomputable def coverTree75 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate831)

/-- The tree of the cell `(1, 0, 11)`. -/
noncomputable def coverTree76 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate832)

/-- The tree of the cell `(1, 0, 12)`. -/
noncomputable def coverTree77 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate833)

/-- The tree of the cell `(1, 0, 13)`. -/
noncomputable def coverTree78 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate834)

/-- The tree of the cell `(1, 0, 14)`. -/
noncomputable def coverTree79 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate835)

/-- The tree of the cell `(1, 0, 15)`. -/
noncomputable def coverTree80 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate836)

/-- The tree of the cell `(1, 0, 16)`. -/
noncomputable def coverTree81 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate837)

/-- The tree of the cell `(1, 0, 17)`. -/
noncomputable def coverTree82 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate838)

/-- The tree of the cell `(1, 1, 0)`. -/
noncomputable def coverTree83 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate842)

/-- The tree of the cell `(1, 1, 9)`. -/
noncomputable def coverTree84 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate866)

/-- The tree of the cell `(1, 1, 10)`. -/
noncomputable def coverTree85 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate843)

/-- The cells of chunk 1 with their trees. -/
noncomputable def chunk1 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((0, 2, 10), coverTree45),
    ((0, 2, 11), coverTree48),
    ((0, 2, 13), coverTree50),
    ((0, 2, 14), coverTree51),
    ((0, 2, 16), coverTree52),
    ((0, 2, 17), coverTree53),
    ((0, 3, 0), coverTree54),
    ((0, 3, 1), coverTree55),
    ((0, 3, 2), coverTree56),
    ((0, 3, 3), coverTree57),
    ((0, 3, 4), coverTree58),
    ((0, 3, 5), coverTree59),
    ((0, 3, 6), coverTree60),
    ((0, 3, 7), coverTree61),
    ((0, 3, 8), coverTree62),
    ((0, 3, 9), coverTree63),
    ((0, 3, 10), coverTree64),
    ((0, 3, 11), coverTree65),
    ((0, 3, 12), coverTree66),
    ((0, 3, 13), coverTree67),
    ((0, 3, 14), coverTree68),
    ((0, 3, 15), coverTree69),
    ((0, 3, 16), coverTree70),
    ((0, 3, 17), coverTree71),
    ((1, 0, 1), coverTree72),
    ((1, 0, 2), coverTree73),
    ((1, 0, 9), coverTree74),
    ((1, 0, 10), coverTree75),
    ((1, 0, 11), coverTree76),
    ((1, 0, 12), coverTree77),
    ((1, 0, 13), coverTree78),
    ((1, 0, 14), coverTree79),
    ((1, 0, 15), coverTree80),
    ((1, 0, 16), coverTree81),
    ((1, 0, 17), coverTree82),
    ((1, 1, 0), coverTree83),
    ((1, 1, 9), coverTree84),
    ((1, 1, 10), coverTree85)]

theorem chunk1_ok : chunk1.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
