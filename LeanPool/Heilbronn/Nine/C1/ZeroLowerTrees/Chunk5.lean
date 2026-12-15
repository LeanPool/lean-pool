/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree182 : Cover.Tree Split :=
  .cert (certificate1136)

/-- The sign tree of the case [0, 3, 7, 8]. -/
noncomputable def coverTree183 : Cover.Tree Split :=
  .cert (certificate1137)

/-- The sign tree of the case [0, 3, 7, 9]. -/
noncomputable def coverTree184 : Cover.Tree Split :=
  .cert (certificate1138)

/-- The sign tree of the case [0, 3, 8, 9]. -/
noncomputable def coverTree185 : Cover.Tree Split :=
  .cert (certificate1139)

/-- The sign tree of the case [0, 3, 8, 10]. -/
noncomputable def coverTree186 : Cover.Tree Split :=
  .cert (certificate1140)

/-- The sign tree of the case [0, 3, 9, 10]. -/
noncomputable def coverTree187 : Cover.Tree Split :=
  .cert (certificate1141)

/-- The sign tree of the case [0, 4, 5, 8]. -/
noncomputable def coverTree188 : Cover.Tree Split :=
  .cert (certificate1142)

/-- The sign tree of the case [0, 4, 7, 8]. -/
noncomputable def coverTree189 : Cover.Tree Split :=
  .cert (certificate1143)

/-- The sign tree of the case [0, 4, 8, 10]. -/
noncomputable def coverTree190 : Cover.Tree Split :=
  .cert (certificate1144)

/-- The sign tree of the case [0, 5, 6, 8]. -/
noncomputable def coverTree191 : Cover.Tree Split :=
  .cert (certificate1145)

/-- The sign tree of the case [0, 5, 7, 8]. -/
noncomputable def coverTree192 : Cover.Tree Split :=
  .cert (certificate1146)

/-- The sign tree of the case [0, 5, 8, 9]. -/
noncomputable def coverTree193 : Cover.Tree Split :=
  .cert (certificate1147)

/-- The sign tree of the case [0, 5, 8, 10]. -/
noncomputable def coverTree194 : Cover.Tree Split :=
  .cert (certificate1148)

/-- The sign tree of the case [0, 6, 7, 8]. -/
noncomputable def coverTree195 : Cover.Tree Split :=
  .cert (certificate1149)

/-- The sign tree of the case [0, 7, 8, 9]. -/
noncomputable def coverTree196 : Cover.Tree Split :=
  .cert (certificate1150)

/-- The sign tree of the case [1, 2, 3, 3]. -/
noncomputable def coverTree197 : Cover.Tree Split :=
  .cert (certificate1151)

/-- The sign tree of the case [1, 2, 3, 8]. -/
noncomputable def coverTree198 : Cover.Tree Split :=
  .cert (certificate1152)

/-- The sign tree of the case [1, 3, 3, 3]. -/
noncomputable def coverTree199 : Cover.Tree Split :=
  .cert (certificate1153)

/-- The sign tree of the case [1, 3, 3, 4]. -/
noncomputable def coverTree200 : Cover.Tree Split :=
  .cert (certificate1154)

/-- The sign tree of the case [1, 3, 3, 6]. -/
noncomputable def coverTree201 : Cover.Tree Split :=
  .node (.tri 1 5 6) [.node (.tri 1 5 7) [.node (.tri 4 7 8) [.cert (certificate1155), .cert
    (certificate1156)], .cert (certificate1157)], .cert (certificate1158)]

/-- The sign tree of the case [1, 3, 3, 7]. -/
noncomputable def coverTree202 : Cover.Tree Split :=
  .cert (certificate1159)

/-- The sign tree of the case [1, 3, 3, 9]. -/
noncomputable def coverTree203 : Cover.Tree Split :=
  .cert (certificate1160)

/-- The sign tree of the case [1, 3, 3, 10]. -/
noncomputable def coverTree204 : Cover.Tree Split :=
  .cert (certificate1161)

/-- The sign tree of the case [1, 3, 4, 8]. -/
noncomputable def coverTree205 : Cover.Tree Split :=
  .cert (certificate1162)

/-- The sign tree of the case [1, 3, 6, 8]. -/
noncomputable def coverTree206 : Cover.Tree Split :=
  .cert (certificate1163)

/-- The sign tree of the case [1, 3, 7, 8]. -/
noncomputable def coverTree207 : Cover.Tree Split :=
  .cert (certificate1164)

/-- The sign tree of the case [1, 3, 8, 9]. -/
noncomputable def coverTree208 : Cover.Tree Split :=
  .cert (certificate1165)

/-- The sign tree of the case [1, 3, 8, 10]. -/
noncomputable def coverTree209 : Cover.Tree Split :=
  .cert (certificate1166)

/-- The sign tree of the case [2, 3, 3, 3]. -/
noncomputable def coverTree210 : Cover.Tree Split :=
  .cert (certificate1167)

/-- The sign tree of the case [2, 3, 3, 4]. -/
noncomputable def coverTree211 : Cover.Tree Split :=
  .cert (certificate1168)

/-- The sign tree of the case [2, 3, 3, 6]. -/
noncomputable def coverTree212 : Cover.Tree Split :=
  .cert (certificate1169)

/-- The sign tree of the case [2, 3, 3, 9]. -/
noncomputable def coverTree213 : Cover.Tree Split :=
  .cert (certificate1170)

/-- The sign tree of the case [2, 3, 4, 8]. -/
noncomputable def coverTree214 : Cover.Tree Split :=
  .cert (certificate1171)

/-- The sign tree of the case [2, 3, 6, 8]. -/
noncomputable def coverTree215 : Cover.Tree Split :=
  .cert (certificate1172)

/-- The sign tree of the case [2, 3, 8, 9]. -/
noncomputable def coverTree216 : Cover.Tree Split :=
  .cert (certificate1173)

/-- The cases of chunk 5 with their trees. -/
noncomputable def chunk5 : List (List ℕ × Cover.Tree Split) :=
  [([0, 3, 6, 8], coverTree182),
    ([0, 3, 7, 8], coverTree183),
    ([0, 3, 7, 9], coverTree184),
    ([0, 3, 8, 9], coverTree185),
    ([0, 3, 8, 10], coverTree186),
    ([0, 3, 9, 10], coverTree187),
    ([0, 4, 5, 8], coverTree188),
    ([0, 4, 7, 8], coverTree189),
    ([0, 4, 8, 10], coverTree190),
    ([0, 5, 6, 8], coverTree191),
    ([0, 5, 7, 8], coverTree192),
    ([0, 5, 8, 9], coverTree193),
    ([0, 5, 8, 10], coverTree194),
    ([0, 6, 7, 8], coverTree195),
    ([0, 7, 8, 9], coverTree196),
    ([1, 2, 3, 3], coverTree197),
    ([1, 2, 3, 8], coverTree198),
    ([1, 3, 3, 3], coverTree199),
    ([1, 3, 3, 4], coverTree200),
    ([1, 3, 3, 6], coverTree201),
    ([1, 3, 3, 7], coverTree202),
    ([1, 3, 3, 9], coverTree203),
    ([1, 3, 3, 10], coverTree204),
    ([1, 3, 4, 8], coverTree205),
    ([1, 3, 6, 8], coverTree206),
    ([1, 3, 7, 8], coverTree207),
    ([1, 3, 8, 9], coverTree208),
    ([1, 3, 8, 10], coverTree209),
    ([2, 3, 3, 3], coverTree210),
    ([2, 3, 3, 4], coverTree211),
    ([2, 3, 3, 6], coverTree212),
    ([2, 3, 3, 9], coverTree213),
    ([2, 3, 4, 8], coverTree214),
    ([2, 3, 6, 8], coverTree215),
    ([2, 3, 8, 9], coverTree216)]

theorem chunk5_ok : chunk5.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
