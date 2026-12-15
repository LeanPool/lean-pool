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

/-! # Zero-lower C1 cover, chunk 10, part 1

Subtrees of the cover `coverTree361` of `Heilbronn.Nine.C1.ZeroLowerModel` (3311 certificate terms),
each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- A subtree of the cover (1687 certificate terms). -/
noncomputable def coverTree365 : Cover.Tree Split :=
  .node (.tri 4 5 6) [
    .cert (certificate1247),
    .node (.tri 1 6 7) [
      .node (.tri 0 6 8) [.node (.tri 3 5 6) [.cert (certificate1248), .cert (certificate1249)],
        .cert (certificate1250)],
      .node (.tri 0 6 8) [
        .node (.tri 0 7 8) [.cert (certificate1251), .cert (certificate1252)],
        .node (.tri 0 5 7) [.node (.tri 2 5 6) [.cert (certificate1253), .cert (certificate1254)],
          .cert (certificate1255)]]]]

theorem tree10_part_1_0_1_ok : checkTree (spec [3, 3, 4, 7]) (pathFacts (spec [3, 3, 4, 7]) []
    [(.tri 0 5 8, 1), (.tri 5 7 8, 0), (.tri 1 5 7, 1)]) coverTree365 = true := by
  tree_decide

/-- A subtree of the cover (1624 certificate terms). -/
noncomputable def coverTree366 : Cover.Tree Split :=
  .node (.tri 0 6 8) [
    .node (.tri 0 6 7) [
      .node (.tri 1 6 7) [.cert (certificate1256), .cert (certificate1257)],
      .node (.tri 4 6 7) [
        .node (.tri 2 5 6) [.cert (certificate1258), .node (.tri 4 5 7) [.cert (certificate1259),
          .cert (certificate1260)]],
        .cert (certificate1261)]],
    .node (.tri 3 5 6) [.cert (certificate1262), .node (.tri 2 5 6) [.cert (certificate1263),
      .cert (certificate1264)]]]

theorem tree10_part_1_1_0_ok : checkTree (spec [3, 3, 4, 7]) (pathFacts (spec [3, 3, 4, 7]) []
    [(.tri 0 5 8, 1), (.tri 5 7 8, 1), (.tri 0 7 8, 0)]) coverTree366 = true := by
  tree_decide

end Heilbronn.Nine.C1ZeroLower.Trees
