/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block10

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 13

The sign trees of 15 word cases (418 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [3, 3, 5, 7]. -/
noncomputable def tree13_0 : Cover.Tree Split :=
  .cert (certificate1290)

/-- The sign tree of the case [3, 3, 5, 9]. -/
noncomputable def tree13_1 : Cover.Tree Split :=
  .cert (certificate1291)

/-- The sign tree of the case [3, 3, 5, 10]. -/
noncomputable def tree13_2 : Cover.Tree Split :=
  .cert (certificate1292)

/-- The sign tree of the case [3, 3, 6, 7]. -/
noncomputable def tree13_3 : Cover.Tree Split :=
  .cert (certificate1293)

/-- The sign tree of the case [3, 3, 7, 9]. -/
noncomputable def tree13_4 : Cover.Tree Split :=
  .cert (certificate1294)

/-- The sign tree of the case [3, 3, 9, 10]. -/
noncomputable def tree13_5 : Cover.Tree Split :=
  .cert (certificate1295)

/-- The sign tree of the case [3, 4, 5, 8]. -/
noncomputable def tree13_6 : Cover.Tree Split :=
  .cert (certificate1296)

/-- The sign tree of the case [3, 4, 7, 8]. -/
noncomputable def tree13_7 : Cover.Tree Split :=
  .cert (certificate1297)

/-- The sign tree of the case [3, 4, 8, 10]. -/
noncomputable def tree13_8 : Cover.Tree Split :=
  .cert (certificate1298)

/-- The sign tree of the case [3, 5, 6, 8]. -/
noncomputable def tree13_9 : Cover.Tree Split :=
  .cert (certificate1299)

/-- The sign tree of the case [3, 5, 7, 8]. -/
noncomputable def tree13_10 : Cover.Tree Split :=
  .cert (certificate1300)

/-- The sign tree of the case [3, 5, 8, 9]. -/
noncomputable def tree13_11 : Cover.Tree Split :=
  .cert (certificate1301)

/-- The sign tree of the case [3, 5, 8, 10]. -/
noncomputable def tree13_12 : Cover.Tree Split :=
  .cert (certificate1302)

/-- The sign tree of the case [3, 6, 7, 8]. -/
noncomputable def tree13_13 : Cover.Tree Split :=
  .cert (certificate1303)

/-- The sign tree of the case [3, 7, 8, 9]. -/
noncomputable def tree13_14 : Cover.Tree Split :=
  .cert (certificate1304)

/-- The cases of chunk 13 with their trees. -/
noncomputable def chunk13 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 5, 7], tree13_0),
    ([3, 3, 5, 9], tree13_1),
    ([3, 3, 5, 10], tree13_2),
    ([3, 3, 6, 7], tree13_3),
    ([3, 3, 7, 9], tree13_4),
    ([3, 3, 9, 10], tree13_5),
    ([3, 4, 5, 8], tree13_6),
    ([3, 4, 7, 8], tree13_7),
    ([3, 4, 8, 10], tree13_8),
    ([3, 5, 6, 8], tree13_9),
    ([3, 5, 7, 8], tree13_10),
    ([3, 5, 8, 9], tree13_11),
    ([3, 5, 8, 10], tree13_12),
    ([3, 6, 7, 8], tree13_13),
    ([3, 7, 8, 9], tree13_14)]

theorem chunk13_ok : chunk13.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
