/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart1
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart2
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart3
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart4
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart5
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart6
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart7
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart8
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart9
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart10
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart11
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart12
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart13
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart14
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart15
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart16
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart17
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart18
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart19
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart20
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart21
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.RootPart22


public import LeanPool.Heilbronn.Nine.SixBoundary.HullModel
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part0
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part1
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part2
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part3
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part4
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part5
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part6
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part7
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part8
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part9
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part10
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part11
public import LeanPool.Heilbronn.Nine.SixBoundary.HullTrees.Part12

/-! # Exact-hull cover

The cover `root` of `Heilbronn.Nine.SixBoundary.HullModel` (35869 certificate terms in 1209 leaves):
the splits above the parts, checked here by `tree_decide`, which takes each part from the theorem of
its module. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryHull.Trees

open Heilbronn.CertificateData

open Cert Cert.Expr Cover Model

/-- The cover of the exact-hull case. -/
noncomputable def root : Cover.Tree Split :=
  .node (.vertex 6 5) [
    .node (.vertex 6 2) [
      .node (.vertex 6 0) [
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_0_0_0_0_0_0_0_0, part_0_0_0_0_0_0_0_1],
            .node (.vertex 7 2) [
            rootPart1,
            rootPart2]]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_0_0_1_0_0_0_0_0, part_0_0_1_0_0_0_0_1],
            .node (.vertex 7 2) [
            rootPart3,
            rootPart4]]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_0_0_2_0_0_0_0_0, part_0_0_2_0_0_0_0_1],
            .node (.vertex 7 2) [
            rootPart5,
            rootPart6]]]]]]],
    .node (.vertex 6 2) [
      .node (.vertex 6 0) [
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_1_0_0_0_0_0_0_0, .node (.vertex 7 0)
              [part_1_0_0_0_0_0_0_1_0, part_1_0_0_0_0_0_0_1_1, part_1_0_0_0_0_0_0_1_2]],
            .node (.vertex 7 2) [
            rootPart7,
            rootPart8]]]],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            rootPart9,
            .node (.vertex 7 2) [
            rootPart10,
            rootPart11]]]],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            rootPart12,
            .node (.vertex 7 2) [
            rootPart13,
            rootPart14]]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_1_0_1_1_0_0_0_0, part_1_0_1_1_0_0_0_1],
            .node (.vertex 7 2) [
            rootPart15,
            rootPart16]]]],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            rootPart17,
            .node (.vertex 7 2) [
            rootPart18,
            rootPart19]]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [],
          .node (.vertex 6 3) [.node (.vertex 6 4) []],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            rootPart20,
            .node (.vertex 7 2) [
            rootPart21,
            rootPart22]]]]]]]]

theorem root_ok : checkTree spec [] root = true := by
  tree_decide 0 0 using
    part_0_0_0_0_0_0_0_0_ok, part_0_0_0_0_0_0_0_1_ok, part_0_0_1_0_0_0_0_0_ok,
    part_0_0_1_0_0_0_0_1_ok, part_0_0_2_0_0_0_0_0_ok, part_0_0_2_0_0_0_0_1_ok,
    part_1_0_0_0_0_0_0_0_ok, part_1_0_0_0_0_0_0_1_0_ok, part_1_0_0_0_0_0_0_1_1_ok,
    part_1_0_0_0_0_0_0_1_2_ok, part_1_0_1_1_0_0_0_0_ok, part_1_0_1_1_0_0_0_1_ok, rootPart1_ok,
    rootPart2_ok, rootPart3_ok, rootPart4_ok, rootPart5_ok, rootPart6_ok, rootPart7_ok,
    rootPart8_ok, rootPart9_ok, rootPart10_ok, rootPart11_ok, rootPart12_ok, rootPart13_ok,
    rootPart14_ok, rootPart15_ok, rootPart16_ok, rootPart17_ok, rootPart18_ok, rootPart19_ok,
    rootPart20_ok, rootPart21_ok, rootPart22_ok

end Heilbronn.Nine.SixBoundaryHull.Trees
