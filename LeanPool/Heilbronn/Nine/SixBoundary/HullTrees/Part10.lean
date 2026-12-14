/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part10Subtree1
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part10Subtree2
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part10Subtree3
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part10Subtree4
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part10Subtree5

public import LeanPool.Heilbronn.Nine.SixBoundary.HullModel

/-! # Exact-hull cover, part 10 assembly

Subtrees of the cover `root` of `Heilbronn.Nine.SixBoundary.HullModel` (2555 certificate terms),
each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryHull.Trees

open Cert Cert.Expr Cover Model

/-- A subtree of the cover (2555 certificate terms). -/
noncomputable def coverPart21 : Cover.Tree Split :=
  .node (.vertex 7 0) [
    .node (.vertex 7 1) [
      partTenSubtree1,
      partTenSubtree2,
      partTenSubtree3],
    partTenSubtree4,
    partTenSubtree5]

theorem part_1_0_1_2_0_0_0_1_ok : checkTree spec (pathFacts spec [] [(.vertex 6 5, 1), (.vertex 6
    2, 0), (.vertex 6 0, 1), (.vertex 6 1, 2), (.vertex 6 3, 0), (.vertex 6 4, 0), (.vertex 7 5,
    0), (.vertex 7 2, 1)]) coverPart21 = true := by
  tree_decide 150 4 using
    partTenSubtree1_ok,
    partTenSubtree2_ok,
    partTenSubtree3_ok,
    partTenSubtree4_ok,
    partTenSubtree5_ok

end Heilbronn.Nine.SixBoundaryHull.Trees
