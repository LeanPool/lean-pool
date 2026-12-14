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

/-! # Zero-lower C1 cover, chunk 10, part 2

Subtrees of the cover `coverTree361` of `Heilbronn.Nine.C1.ZeroLowerModel` (1333 certificate terms),
each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- A subtree of the cover (1333 certificate terms). -/
noncomputable def coverTree367 : Cover.Tree Split :=
  .node (.tri 0 6 7) [
    .node (.tri 1 6 7) [
      .node (.tri 4 5 7) [.cert (certificate1265), .cert (certificate1266)],
      .node (.tri 4 5 7) [.cert (certificate1267), .cert (certificate1268)]],
    .node (.tri 4 6 7) [.node (.tri 4 5 7) [.cert (certificate1269), .cert (certificate1270)],
      .cert (certificate1271)]]

theorem tree10_part_1_1_1_ok : checkTree (spec [3, 3, 4, 7]) (pathFacts (spec [3, 3, 4, 7]) []
    [(.tri 0 5 8, 1), (.tri 5 7 8, 1), (.tri 0 7 8, 1)]) coverTree367 = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
