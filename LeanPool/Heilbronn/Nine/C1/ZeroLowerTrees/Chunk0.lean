/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block7
public import LeanPool.Heilbronn.Nine.CertificateData.Block8

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 0

The sign trees of 29 word cases (2507 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [0, 0, 3, 4]. -/
noncomputable def coverTree3 : Cover.Tree Split :=
  .cert (certificate1041)

/-- The sign tree of the case [0, 0, 3, 5]. -/
noncomputable def coverTree6 : Cover.Tree Split :=
  .node (.tri 5 6 8) [.node (.tri 4 5 8) [.cert (certificate1042), .node (.tri 3 5 8) [.cert
    (certificate1043), .node (.tri 1 7 8) [.cert (certificate1044), .cert (certificate1045)]]],
    .node (.tri 3 5 6) [.cert (certificate1046), .cert (certificate1047)]]

/-- The sign tree of the case [0, 0, 3, 6]. -/
noncomputable def coverTree8 : Cover.Tree Split :=
  .cert (certificate1048)

/-- The sign tree of the case [0, 0, 3, 7]. -/
noncomputable def coverTree10 : Cover.Tree Split :=
  .cert (certificate1049)

/-- The sign tree of the case [0, 0, 3, 9]. -/
noncomputable def coverTree11 : Cover.Tree Split :=
  .cert (certificate1050)

/-- The sign tree of the case [0, 0, 3, 10]. -/
noncomputable def coverTree12 : Cover.Tree Split :=
  .cert (certificate1051)

/-- The sign tree of the case [0, 0, 4, 5]. -/
noncomputable def coverTree13 : Cover.Tree Split :=
  .cert (certificate1052)

/-- The sign tree of the case [0, 0, 4, 7]. -/
noncomputable def coverTree14 : Cover.Tree Split :=
  .cert (certificate1053)

/-- The sign tree of the case [0, 0, 4, 10]. -/
noncomputable def coverTree15 : Cover.Tree Split :=
  .cert (certificate1054)

/-- The sign tree of the case [0, 0, 5, 6]. -/
noncomputable def coverTree16 : Cover.Tree Split :=
  .cert (certificate1055)

/-- The sign tree of the case [0, 0, 5, 7]. -/
noncomputable def coverTree17 : Cover.Tree Split :=
  .cert (certificate1056)

/-- The sign tree of the case [0, 0, 5, 9]. -/
noncomputable def coverTree18 : Cover.Tree Split :=
  .cert (certificate1057)

/-- The sign tree of the case [0, 0, 5, 10]. -/
noncomputable def coverTree19 : Cover.Tree Split :=
  .cert (certificate1058)

/-- The sign tree of the case [0, 0, 6, 7]. -/
noncomputable def coverTree20 : Cover.Tree Split :=
  .cert (certificate1059)

/-- The sign tree of the case [0, 0, 7, 9]. -/
noncomputable def coverTree21 : Cover.Tree Split :=
  .cert (certificate1060)

/-- The sign tree of the case [0, 0, 9, 10]. -/
noncomputable def coverTree22 : Cover.Tree Split :=
  .cert (certificate1061)

/-- The sign tree of the case [0, 1, 3, 3]. -/
noncomputable def coverTree23 : Cover.Tree Split :=
  .node (.tri 1 6 7) [.cert (certificate1062), .cert (certificate1063)]

/-- The sign tree of the case [0, 1, 3, 4]. -/
noncomputable def coverTree24 : Cover.Tree Split :=
  .cert (certificate1064)

/-- The sign tree of the case [0, 1, 3, 6]. -/
noncomputable def coverTree25 : Cover.Tree Split :=
  .cert (certificate1065)

/-- The sign tree of the case [0, 1, 3, 7]. -/
noncomputable def coverTree26 : Cover.Tree Split :=
  .cert (certificate1066)

/-- The sign tree of the case [0, 1, 3, 8]. -/
noncomputable def coverTree27 : Cover.Tree Split :=
  .cert (certificate1067)

/-- The sign tree of the case [0, 1, 3, 9]. -/
noncomputable def coverTree28 : Cover.Tree Split :=
  .cert (certificate1068)

/-- The sign tree of the case [0, 1, 3, 10]. -/
noncomputable def coverTree29 : Cover.Tree Split :=
  .cert (certificate1069)

/-- The sign tree of the case [0, 1, 4, 8]. -/
noncomputable def coverTree30 : Cover.Tree Split :=
  .cert (certificate1070)

/-- The sign tree of the case [0, 1, 6, 8]. -/
noncomputable def coverTree31 : Cover.Tree Split :=
  .cert (certificate1071)

/-- The sign tree of the case [0, 1, 7, 8]. -/
noncomputable def coverTree32 : Cover.Tree Split :=
  .cert (certificate1072)

/-- The sign tree of the case [0, 1, 8, 9]. -/
noncomputable def coverTree33 : Cover.Tree Split :=
  .cert (certificate1073)

/-- The sign tree of the case [0, 1, 8, 10]. -/
noncomputable def coverTree34 : Cover.Tree Split :=
  .cert (certificate1074)

/-- The sign tree of the case [0, 2, 3, 3]. -/
noncomputable def coverTree35 : Cover.Tree Split :=
  .cert (certificate1075)

/-- The cases of chunk 0 with their trees. -/
noncomputable def chunk0 : List (List ℕ × Cover.Tree Split) :=
  [([0, 0, 3, 4], coverTree3),
    ([0, 0, 3, 5], coverTree6),
    ([0, 0, 3, 6], coverTree8),
    ([0, 0, 3, 7], coverTree10),
    ([0, 0, 3, 9], coverTree11),
    ([0, 0, 3, 10], coverTree12),
    ([0, 0, 4, 5], coverTree13),
    ([0, 0, 4, 7], coverTree14),
    ([0, 0, 4, 10], coverTree15),
    ([0, 0, 5, 6], coverTree16),
    ([0, 0, 5, 7], coverTree17),
    ([0, 0, 5, 9], coverTree18),
    ([0, 0, 5, 10], coverTree19),
    ([0, 0, 6, 7], coverTree20),
    ([0, 0, 7, 9], coverTree21),
    ([0, 0, 9, 10], coverTree22),
    ([0, 1, 3, 3], coverTree23),
    ([0, 1, 3, 4], coverTree24),
    ([0, 1, 3, 6], coverTree25),
    ([0, 1, 3, 7], coverTree26),
    ([0, 1, 3, 8], coverTree27),
    ([0, 1, 3, 9], coverTree28),
    ([0, 1, 3, 10], coverTree29),
    ([0, 1, 4, 8], coverTree30),
    ([0, 1, 6, 8], coverTree31),
    ([0, 1, 7, 8], coverTree32),
    ([0, 1, 8, 9], coverTree33),
    ([0, 1, 8, 10], coverTree34),
    ([0, 2, 3, 3], coverTree35)]

theorem chunk0_ok : chunk0.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
