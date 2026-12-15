/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree452 : Cover.Tree Split :=
  .cert (certificate1290)

/-- The sign tree of the case [3, 3, 5, 9]. -/
noncomputable def coverTree453 : Cover.Tree Split :=
  .cert (certificate1291)

/-- The sign tree of the case [3, 3, 5, 10]. -/
noncomputable def coverTree454 : Cover.Tree Split :=
  .cert (certificate1292)

/-- The sign tree of the case [3, 3, 6, 7]. -/
noncomputable def coverTree455 : Cover.Tree Split :=
  .cert (certificate1293)

/-- The sign tree of the case [3, 3, 7, 9]. -/
noncomputable def coverTree456 : Cover.Tree Split :=
  .cert (certificate1294)

/-- The sign tree of the case [3, 3, 9, 10]. -/
noncomputable def coverTree457 : Cover.Tree Split :=
  .cert (certificate1295)

/-- The sign tree of the case [3, 4, 5, 8]. -/
noncomputable def coverTree458 : Cover.Tree Split :=
  .cert (certificate1296)

/-- The sign tree of the case [3, 4, 7, 8]. -/
noncomputable def coverTree459 : Cover.Tree Split :=
  .cert (certificate1297)

/-- The sign tree of the case [3, 4, 8, 10]. -/
noncomputable def coverTree460 : Cover.Tree Split :=
  .cert (certificate1298)

/-- The sign tree of the case [3, 5, 6, 8]. -/
noncomputable def coverTree461 : Cover.Tree Split :=
  .cert (certificate1299)

/-- The sign tree of the case [3, 5, 7, 8]. -/
noncomputable def coverTree462 : Cover.Tree Split :=
  .cert (certificate1300)

/-- The sign tree of the case [3, 5, 8, 9]. -/
noncomputable def coverTree463 : Cover.Tree Split :=
  .cert (certificate1301)

/-- The sign tree of the case [3, 5, 8, 10]. -/
noncomputable def coverTree464 : Cover.Tree Split :=
  .cert (certificate1302)

/-- The sign tree of the case [3, 6, 7, 8]. -/
noncomputable def coverTree465 : Cover.Tree Split :=
  .cert (certificate1303)

/-- The sign tree of the case [3, 7, 8, 9]. -/
noncomputable def coverTree466 : Cover.Tree Split :=
  .cert (certificate1304)

/-- The cases of chunk 13 with their trees. -/
noncomputable def chunk13 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 5, 7], coverTree452),
    ([3, 3, 5, 9], coverTree453),
    ([3, 3, 5, 10], coverTree454),
    ([3, 3, 6, 7], coverTree455),
    ([3, 3, 7, 9], coverTree456),
    ([3, 3, 9, 10], coverTree457),
    ([3, 4, 5, 8], coverTree458),
    ([3, 4, 7, 8], coverTree459),
    ([3, 4, 8, 10], coverTree460),
    ([3, 5, 6, 8], coverTree461),
    ([3, 5, 7, 8], coverTree462),
    ([3, 5, 8, 9], coverTree463),
    ([3, 5, 8, 10], coverTree464),
    ([3, 6, 7, 8], coverTree465),
    ([3, 7, 8, 9], coverTree466)]

theorem chunk13_ok : chunk13.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
