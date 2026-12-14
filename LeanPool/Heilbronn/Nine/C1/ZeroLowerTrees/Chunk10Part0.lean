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

/-! # Zero-lower C1 cover, chunk 10, part 0

Subtrees of the cover `coverTree361` of `Heilbronn.Nine.C1.ZeroLowerModel` (2999 certificate terms),
each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- A subtree of the cover (1775 certificate terms). -/
noncomputable def coverTree362 : Cover.Tree Split :=
  .node (.tri 3 5 6) [
    .node (.tri 0 6 7) [
      .node (.tri 6 7 8) [.cert (certificate1229), .cert (certificate1230)],
      .node (.tri 5 6 7) [.cert (certificate1231), .cert (certificate1232)]],
    .node (.tri 6 7 8) [
      .cert (certificate1233),
      .node (.tri 2 5 6) [
        .node (.tri 1 5 6) [.cert (certificate1234), .cert (certificate1235)],
        .node (.tri 0 6 7) [.cert (certificate1236), .cert (certificate1237)]]]]

theorem tree10_part_0_1_0_ok : checkTree (spec [3, 3, 4, 7]) (pathFacts (spec [3, 3, 4, 7]) []
    [(.tri 0 5 8, 0), (.tri 0 5 7, 1), (.tri 4 5 7, 0)]) coverTree362 = true := by
  tree_decide

/-- A subtree of the cover (1224 certificate terms). -/
noncomputable def coverTree363 : Cover.Tree Split :=
  .node (.tri 3 5 6) [
    .cert (certificate1238),
    .node (.tri 4 6 7) [
      .node (.tri 6 7 8) [.cert (certificate1239), .node (.tri 2 5 6) [.cert (certificate1240),
        .cert (certificate1241)]],
      .node (.tri 2 5 6) [.cert (certificate1242), .cert (certificate1243)]]]

theorem tree10_part_0_1_1_ok : checkTree (spec [3, 3, 4, 7]) (pathFacts (spec [3, 3, 4, 7]) []
    [(.tri 0 5 8, 0), (.tri 0 5 7, 1), (.tri 4 5 7, 1)]) coverTree363 = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
