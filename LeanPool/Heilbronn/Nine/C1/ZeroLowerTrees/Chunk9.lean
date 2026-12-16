/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block9

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Zero-lower C1 cover, chunk 9

The sign trees of 4 word cases (1265 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case [3, 3, 3, 7]. -/
noncomputable def coverTree329 : Cover.Tree Split :=
  .node .three [.node (.tri 1 5 7) [.cert (certificate1213), .cert (certificate1214)], .node (.tri
    4 5 6) [.node (.tri 1 6 7) [.node (.tri 0 6 8) [.cert (certificate1215), .cert
    (certificate1216)], .cert (certificate1217)], .cert (certificate1218)], .node (.tri 4 5 7)
    [.cert (certificate1219), .cert (certificate1220)]]

/-- The sign tree of the case [3, 3, 3, 9]. -/
noncomputable def coverTree330 : Cover.Tree Split :=
  .cert (certificate1221)

/-- The sign tree of the case [3, 3, 3, 10]. -/
noncomputable def coverTree331 : Cover.Tree Split :=
  .cert (certificate1222)

/-- The sign tree of the case [3, 3, 4, 5]. -/
noncomputable def coverTree332 : Cover.Tree Split :=
  .cert (certificate1223)

/-- The cases of chunk 9 with their trees. -/
noncomputable def chunk9 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 3, 7], coverTree329),
    ([3, 3, 3, 9], coverTree330),
    ([3, 3, 3, 10], coverTree331),
    ([3, 3, 4, 5], coverTree332)]

theorem chunk9_ok : chunk9.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
