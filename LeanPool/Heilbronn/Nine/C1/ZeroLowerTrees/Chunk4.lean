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

/-! # Zero-lower C1 cover, chunk 4

The sign trees of 9 word cases (2568 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [0, 3, 4, 7]. -/
noncomputable def coverTree150 : Cover.Tree Split :=
  .node (.tri 6 7 8) [.node (.tri 1 6 7) [.node (.tri 3 5 7) [.cert (certificate1119), .cert
    (certificate1120)], .node (.tri 3 5 7) [.cert (certificate1121), .cert (certificate1122)]],
    .node (.tri 4 6 7) [.node (.tri 3 5 7) [.cert (certificate1123), .cert (certificate1124)],
    .cert (certificate1125)]]

/-- The sign tree of the case [0, 3, 4, 8]. -/
noncomputable def coverTree151 : Cover.Tree Split :=
  .cert (certificate1126)

/-- The sign tree of the case [0, 3, 4, 10]. -/
noncomputable def coverTree152 : Cover.Tree Split :=
  .cert (certificate1127)

/-- The sign tree of the case [0, 3, 5, 6]. -/
noncomputable def coverTree153 : Cover.Tree Split :=
  .node (.tri 1 6 7) [.cert (certificate1128), .node (.tri 4 6 8) [.cert (certificate1129), .cert
    (certificate1130)]]

/-- The sign tree of the case [0, 3, 5, 7]. -/
noncomputable def coverTree154 : Cover.Tree Split :=
  .cert (certificate1131)

/-- The sign tree of the case [0, 3, 5, 8]. -/
noncomputable def coverTree155 : Cover.Tree Split :=
  .cert (certificate1132)

/-- The sign tree of the case [0, 3, 5, 9]. -/
noncomputable def coverTree156 : Cover.Tree Split :=
  .cert (certificate1133)

/-- The sign tree of the case [0, 3, 5, 10]. -/
noncomputable def coverTree157 : Cover.Tree Split :=
  .cert (certificate1134)

/-- The sign tree of the case [0, 3, 6, 7]. -/
noncomputable def coverTree158 : Cover.Tree Split :=
  .cert (certificate1135)

/-- The cases of chunk 4 with their trees. -/
noncomputable def chunk4 : List (List ℕ × Cover.Tree Split) :=
  [([0, 3, 4, 7], coverTree150),
    ([0, 3, 4, 8], coverTree151),
    ([0, 3, 4, 10], coverTree152),
    ([0, 3, 5, 6], coverTree153),
    ([0, 3, 5, 7], coverTree154),
    ([0, 3, 5, 8], coverTree155),
    ([0, 3, 5, 9], coverTree156),
    ([0, 3, 5, 10], coverTree157),
    ([0, 3, 6, 7], coverTree158)]

theorem chunk4_ok : chunk4.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
