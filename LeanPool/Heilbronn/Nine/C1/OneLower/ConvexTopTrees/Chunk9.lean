/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block1
public import LeanPool.Heilbronn.Nine.CertificateData.Block2

public import LeanPool.Heilbronn.Nine.C1.OneLower.ConvexTopModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex-top one-lower cover, chunk 9 (generated)

32 cells, 2566 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 4, 20)`. -/
noncomputable def tree9_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate204)

/-- The tree of the cell `(false, 4, 21)`. -/
noncomputable def tree9_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate205)

/-- The tree of the cell `(false, 4, 22)`. -/
noncomputable def tree9_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate206)

/-- The tree of the cell `(false, 4, 23)`. -/
noncomputable def tree9_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate207)

/-- The tree of the cell `(false, 4, 24)`. -/
noncomputable def tree9_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate208)

/-- The tree of the cell `(false, 4, 25)`. -/
noncomputable def tree9_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate209)

/-- The tree of the cell `(false, 4, 26)`. -/
noncomputable def tree9_6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate210)

/-- The tree of the cell `(false, 4, 27)`. -/
noncomputable def tree9_7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate211)

/-- The tree of the cell `(false, 4, 28)`. -/
noncomputable def tree9_8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate212)

/-- The tree of the cell `(true, 0, 0)`. -/
noncomputable def tree9_9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1)

/-- The tree of the cell `(true, 0, 1)`. -/
noncomputable def tree9_10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate2)

/-- The tree of the cell `(true, 0, 2)`. -/
noncomputable def tree9_11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate3)

/-- The tree of the cell `(true, 0, 3)`. -/
noncomputable def tree9_12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate4)

/-- The tree of the cell `(true, 0, 4)`. -/
noncomputable def tree9_13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate5)

/-- The tree of the cell `(true, 0, 5)`. -/
noncomputable def tree9_14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate6)

/-- The tree of the cell `(true, 0, 6)`. -/
noncomputable def tree9_15 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate7)

/-- The tree of the cell `(true, 0, 7)`. -/
noncomputable def tree9_16 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate8)

/-- The tree of the cell `(true, 0, 8)`. -/
noncomputable def tree9_17 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate9)

/-- The tree of the cell `(true, 0, 9)`. -/
noncomputable def tree9_18 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate10)

/-- The tree of the cell `(true, 1, 0)`. -/
noncomputable def tree9_19 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate11)

/-- The tree of the cell `(true, 1, 1)`. -/
noncomputable def tree9_20 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate12)

/-- The tree of the cell `(true, 1, 2)`. -/
noncomputable def tree9_21 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate13)

/-- The tree of the cell `(true, 1, 3)`. -/
noncomputable def tree9_22 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate14)

/-- The tree of the cell `(true, 1, 4)`. -/
noncomputable def tree9_23 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate15)

/-- The tree of the cell `(true, 1, 5)`. -/
noncomputable def tree9_24 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate16)

/-- The tree of the cell `(true, 1, 6)`. -/
noncomputable def tree9_25 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 4 7 8) [.cert (certificate17), .cert (certificate18)]

/-- The tree of the cell `(true, 1, 7)`. -/
noncomputable def tree9_26 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate19)

/-- The tree of the cell `(true, 1, 8)`. -/
noncomputable def tree9_27 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate20)

/-- The tree of the cell `(true, 1, 9)`. -/
noncomputable def tree9_28 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate21)

/-- The tree of the cell `(true, 2, 0)`. -/
noncomputable def tree9_29 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate22)

/-- The tree of the cell `(true, 2, 1)`. -/
noncomputable def tree9_30 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate23)

/-- The tree of the cell `(true, 2, 2)`. -/
noncomputable def tree9_31 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate24)

/-- The cells of chunk 9 with their trees. -/
noncomputable def chunk9 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 4, 20), tree9_0),
    ((false, 4, 21), tree9_1),
    ((false, 4, 22), tree9_2),
    ((false, 4, 23), tree9_3),
    ((false, 4, 24), tree9_4),
    ((false, 4, 25), tree9_5),
    ((false, 4, 26), tree9_6),
    ((false, 4, 27), tree9_7),
    ((false, 4, 28), tree9_8),
    ((true, 0, 0), tree9_9),
    ((true, 0, 1), tree9_10),
    ((true, 0, 2), tree9_11),
    ((true, 0, 3), tree9_12),
    ((true, 0, 4), tree9_13),
    ((true, 0, 5), tree9_14),
    ((true, 0, 6), tree9_15),
    ((true, 0, 7), tree9_16),
    ((true, 0, 8), tree9_17),
    ((true, 0, 9), tree9_18),
    ((true, 1, 0), tree9_19),
    ((true, 1, 1), tree9_20),
    ((true, 1, 2), tree9_21),
    ((true, 1, 3), tree9_22),
    ((true, 1, 4), tree9_23),
    ((true, 1, 5), tree9_24),
    ((true, 1, 6), tree9_25),
    ((true, 1, 7), tree9_26),
    ((true, 1, 8), tree9_27),
    ((true, 1, 9), tree9_28),
    ((true, 2, 0), tree9_29),
    ((true, 2, 1), tree9_30),
    ((true, 2, 2), tree9_31)]

theorem chunk9_ok : chunk9.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
