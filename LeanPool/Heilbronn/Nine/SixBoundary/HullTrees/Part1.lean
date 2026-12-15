/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1Subtree1
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1Subtree2
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1Subtree3
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1Subtree4
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1Subtree5
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1Subtree6
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1Subtree7

public import LeanPool.Heilbronn.Nine.CertificateData.Block13

public import LeanPool.Heilbronn.Nine.SixBoundary.HullModel

/-! # Exact-hull cover, part 1 assembly

Subtrees of the cover `root` of `Heilbronn.Nine.SixBoundary.HullModel` (2920 certificate terms),
each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryHull.Trees

open Heilbronn.CertificateData

open Cert Cert.Expr Cover Model

/-- A subtree of the cover (2920 certificate terms). -/
noncomputable def coverPart2 : Cover.Tree Split :=
  .node (.vertex 7 0) [
    .node (.vertex 7 1) [
      partOneSubtree1,
      partOneSubtree2,
      partOneSubtree3],
    .node (.vertex 7 1) [
      .node (.vertex 7 3) [],
      partOneSubtree4,
      partOneSubtree5],
    .node (.vertex 7 1) [
      .node (.vertex 7 3) [],
      .node (.vertex 7 3) [.node (.vertex 7 4) []],
      .node (.vertex 7 3) [
        .node (.vertex 7 4) [
          .node (.vertex 8 5) [
            partOneSubtree6,
            partOneSubtree7]]]]]

theorem part_0_0_0_0_0_0_0_1_ok : checkTree spec (pathFacts spec [] [(.vertex 6 5, 0), (.vertex 6
    2, 0), (.vertex 6 0, 0), (.vertex 6 1, 0), (.vertex 6 3, 0), (.vertex 6 4, 0), (.vertex 7 5,
    0), (.vertex 7 2, 1)]) coverPart2 = true := by
  tree_decide 150 4 using
    partOneSubtree1_ok,
    partOneSubtree2_ok,
    partOneSubtree3_ok,
    partOneSubtree4_ok,
    partOneSubtree5_ok,
    partOneSubtree6_ok,
    partOneSubtree7_ok

end Heilbronn.Nine.SixBoundaryHull.Trees
