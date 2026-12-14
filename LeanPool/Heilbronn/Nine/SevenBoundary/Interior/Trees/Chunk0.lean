/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block10

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Seven-boundary interior cover, chunk 0

The trees of 9 cases (2494 certificate terms), checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SevenInterior.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The tree of the case [38]. -/
noncomputable def coverTree3 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.cert (certificate1311), .node (.cut 1 (1 / 2)) [.cert
    (certificate1312), .node (.cut 5 (1 / 2)) [.cert (certificate1313), .node (.cut 5 (3 / 4))
    [.cert (certificate1314), .cert (certificate1315)]]]]

/-- The tree of the case [40]. -/
noncomputable def coverTree6 : Cover.Tree Split :=
  .node (.cut 7 (1 / 2)) [.node (.cut 3 (1 / 2)) [.cert (certificate1316), .node (.cut 4 (1 / 2))
    [.node (.cut 4 (1 / 4)) [.cert (certificate1317), .node (.cut 1 (1 / 2)) [.cert
    (certificate1318), .cert (certificate1319)]], .node (.cut 1 (1 / 2)) [.cert (certificate1320),
    .cert (certificate1321)]]], .node (.cut 5 (1 / 2)) [.node (.cut 1 (1 / 2)) [.cert
    (certificate1322), .cert (certificate1323)], .node (.cut 1 (1 / 2)) [.cert (certificate1324),
    .node (.cut 3 (1 / 2)) [.cert (certificate1325), .node (.cut 4 (1 / 2)) [.cert
    (certificate1326), .cert (certificate1327)]]]]]

/-- The tree of the case [43]. -/
noncomputable def coverTree8 : Cover.Tree Split :=
  .node (.cut 5 (1 / 2)) [.node (.cut 1 (1 / 2)) [.cert (certificate1328), .cert
    (certificate1329)], .node (.cut 1 (1 / 2)) [.cert (certificate1330), .node (.cut 5 (3 / 4))
    [.node (.cut 1 (3 / 4)) [.cert (certificate1331), .cert (certificate1332)], .cert
    (certificate1333)]]]

/-- The tree of the case [47]. -/
noncomputable def coverTree10 : Cover.Tree Split :=
  .node (.cut 1 (1 / 2)) [.cert (certificate1334), .cert (certificate1335)]

/-- The tree of the case [6, 7]. -/
noncomputable def coverTree11 : Cover.Tree Split :=
  .cert (certificate1336)

/-- The tree of the case [6, 8]. -/
noncomputable def coverTree12 : Cover.Tree Split :=
  .cert (certificate1337)

/-- The tree of the case [6, 11]. -/
noncomputable def coverTree13 : Cover.Tree Split :=
  .cert (certificate1338)

/-- The tree of the case [6, 12]. -/
noncomputable def coverTree14 : Cover.Tree Split :=
  .cert (certificate1339)

/-- The tree of the case [6, 14]. -/
noncomputable def coverTree15 : Cover.Tree Split :=
  .cert (certificate1340)

/-- The cases of chunk 0 with their trees. -/
noncomputable def chunk0 : List (List ℕ × Cover.Tree Split) :=
  [([38], coverTree3),
    ([40], coverTree6),
    ([43], coverTree8),
    ([47], coverTree10),
    ([6, 7], coverTree11),
    ([6, 8], coverTree12),
    ([6, 11], coverTree13),
    ([6, 12], coverTree14),
    ([6, 14], coverTree15)]

theorem chunk0_ok : chunk0.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide

end Heilbronn.Nine.SevenInterior.Trees
