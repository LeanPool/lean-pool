/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block8

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 5

The sign trees of 35 word cases (2356 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [0, 3, 6, 8]. -/
noncomputable def tree5_0 : Cover.Tree Split :=
  .cert (certificate1136)

/-- The sign tree of the case [0, 3, 7, 8]. -/
noncomputable def tree5_1 : Cover.Tree Split :=
  .cert (certificate1137)

/-- The sign tree of the case [0, 3, 7, 9]. -/
noncomputable def tree5_2 : Cover.Tree Split :=
  .cert (certificate1138)

/-- The sign tree of the case [0, 3, 8, 9]. -/
noncomputable def tree5_3 : Cover.Tree Split :=
  .cert (certificate1139)

/-- The sign tree of the case [0, 3, 8, 10]. -/
noncomputable def tree5_4 : Cover.Tree Split :=
  .cert (certificate1140)

/-- The sign tree of the case [0, 3, 9, 10]. -/
noncomputable def tree5_5 : Cover.Tree Split :=
  .cert (certificate1141)

/-- The sign tree of the case [0, 4, 5, 8]. -/
noncomputable def tree5_6 : Cover.Tree Split :=
  .cert (certificate1142)

/-- The sign tree of the case [0, 4, 7, 8]. -/
noncomputable def tree5_7 : Cover.Tree Split :=
  .cert (certificate1143)

/-- The sign tree of the case [0, 4, 8, 10]. -/
noncomputable def tree5_8 : Cover.Tree Split :=
  .cert (certificate1144)

/-- The sign tree of the case [0, 5, 6, 8]. -/
noncomputable def tree5_9 : Cover.Tree Split :=
  .cert (certificate1145)

/-- The sign tree of the case [0, 5, 7, 8]. -/
noncomputable def tree5_10 : Cover.Tree Split :=
  .cert (certificate1146)

/-- The sign tree of the case [0, 5, 8, 9]. -/
noncomputable def tree5_11 : Cover.Tree Split :=
  .cert (certificate1147)

/-- The sign tree of the case [0, 5, 8, 10]. -/
noncomputable def tree5_12 : Cover.Tree Split :=
  .cert (certificate1148)

/-- The sign tree of the case [0, 6, 7, 8]. -/
noncomputable def tree5_13 : Cover.Tree Split :=
  .cert (certificate1149)

/-- The sign tree of the case [0, 7, 8, 9]. -/
noncomputable def tree5_14 : Cover.Tree Split :=
  .cert (certificate1150)

/-- The sign tree of the case [1, 2, 3, 3]. -/
noncomputable def tree5_15 : Cover.Tree Split :=
  .cert (certificate1151)

/-- The sign tree of the case [1, 2, 3, 8]. -/
noncomputable def tree5_16 : Cover.Tree Split :=
  .cert (certificate1152)

/-- The sign tree of the case [1, 3, 3, 3]. -/
noncomputable def tree5_17 : Cover.Tree Split :=
  .cert (certificate1153)

/-- The sign tree of the case [1, 3, 3, 4]. -/
noncomputable def tree5_18 : Cover.Tree Split :=
  .cert (certificate1154)

/-- The sign tree of the case [1, 3, 3, 6]. -/
noncomputable def tree5_19 : Cover.Tree Split :=
  .node (.tri 1 5 6) [.node (.tri 1 5 7) [.node (.tri 4 7 8) [.cert (certificate1155), .cert
    (certificate1156)], .cert (certificate1157)], .cert (certificate1158)]

/-- The sign tree of the case [1, 3, 3, 7]. -/
noncomputable def tree5_20 : Cover.Tree Split :=
  .cert (certificate1159)

/-- The sign tree of the case [1, 3, 3, 9]. -/
noncomputable def tree5_21 : Cover.Tree Split :=
  .cert (certificate1160)

/-- The sign tree of the case [1, 3, 3, 10]. -/
noncomputable def tree5_22 : Cover.Tree Split :=
  .cert (certificate1161)

/-- The sign tree of the case [1, 3, 4, 8]. -/
noncomputable def tree5_23 : Cover.Tree Split :=
  .cert (certificate1162)

/-- The sign tree of the case [1, 3, 6, 8]. -/
noncomputable def tree5_24 : Cover.Tree Split :=
  .cert (certificate1163)

/-- The sign tree of the case [1, 3, 7, 8]. -/
noncomputable def tree5_25 : Cover.Tree Split :=
  .cert (certificate1164)

/-- The sign tree of the case [1, 3, 8, 9]. -/
noncomputable def tree5_26 : Cover.Tree Split :=
  .cert (certificate1165)

/-- The sign tree of the case [1, 3, 8, 10]. -/
noncomputable def tree5_27 : Cover.Tree Split :=
  .cert (certificate1166)

/-- The sign tree of the case [2, 3, 3, 3]. -/
noncomputable def tree5_28 : Cover.Tree Split :=
  .cert (certificate1167)

/-- The sign tree of the case [2, 3, 3, 4]. -/
noncomputable def tree5_29 : Cover.Tree Split :=
  .cert (certificate1168)

/-- The sign tree of the case [2, 3, 3, 6]. -/
noncomputable def tree5_30 : Cover.Tree Split :=
  .cert (certificate1169)

/-- The sign tree of the case [2, 3, 3, 9]. -/
noncomputable def tree5_31 : Cover.Tree Split :=
  .cert (certificate1170)

/-- The sign tree of the case [2, 3, 4, 8]. -/
noncomputable def tree5_32 : Cover.Tree Split :=
  .cert (certificate1171)

/-- The sign tree of the case [2, 3, 6, 8]. -/
noncomputable def tree5_33 : Cover.Tree Split :=
  .cert (certificate1172)

/-- The sign tree of the case [2, 3, 8, 9]. -/
noncomputable def tree5_34 : Cover.Tree Split :=
  .cert (certificate1173)

/-- The cases of chunk 5 with their trees. -/
noncomputable def chunk5 : List (List ℕ × Cover.Tree Split) :=
  [([0, 3, 6, 8], tree5_0),
    ([0, 3, 7, 8], tree5_1),
    ([0, 3, 7, 9], tree5_2),
    ([0, 3, 8, 9], tree5_3),
    ([0, 3, 8, 10], tree5_4),
    ([0, 3, 9, 10], tree5_5),
    ([0, 4, 5, 8], tree5_6),
    ([0, 4, 7, 8], tree5_7),
    ([0, 4, 8, 10], tree5_8),
    ([0, 5, 6, 8], tree5_9),
    ([0, 5, 7, 8], tree5_10),
    ([0, 5, 8, 9], tree5_11),
    ([0, 5, 8, 10], tree5_12),
    ([0, 6, 7, 8], tree5_13),
    ([0, 7, 8, 9], tree5_14),
    ([1, 2, 3, 3], tree5_15),
    ([1, 2, 3, 8], tree5_16),
    ([1, 3, 3, 3], tree5_17),
    ([1, 3, 3, 4], tree5_18),
    ([1, 3, 3, 6], tree5_19),
    ([1, 3, 3, 7], tree5_20),
    ([1, 3, 3, 9], tree5_21),
    ([1, 3, 3, 10], tree5_22),
    ([1, 3, 4, 8], tree5_23),
    ([1, 3, 6, 8], tree5_24),
    ([1, 3, 7, 8], tree5_25),
    ([1, 3, 8, 9], tree5_26),
    ([1, 3, 8, 10], tree5_27),
    ([2, 3, 3, 3], tree5_28),
    ([2, 3, 3, 4], tree5_29),
    ([2, 3, 3, 6], tree5_30),
    ([2, 3, 3, 9], tree5_31),
    ([2, 3, 4, 8], tree5_32),
    ([2, 3, 6, 8], tree5_33),
    ([2, 3, 8, 9], tree5_34)]

theorem chunk5_ok : chunk5.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
