/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block26
public import LeanPool.Heilbronn.Nine.CertificateData.Block27

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperModel
public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperTrees.Part0
public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperTrees.Part1
public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperTrees.Part2
public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperTrees.Part3
public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperTrees.Part4
public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperTrees.Part5

/-! # Two-side-upper cover

The cover `tree` of `Heilbronn.Nine.SixBoundary.TwoSideUpperModel` (14307 certificate terms in 82
leaves): the splits above the parts, checked here by `tree_decide`, which takes each part from the
theorem of its module. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees

open Heilbronn.CertificateData
open Cover Model

/-- The word cover of `Q`. -/
noncomputable def tree : Cover.Tree Split :=
  .node (.vertex 7) [
    .node (.vertex 2) [
      .node (.vertex 5) [
        .node (.vertex 0) [
          .node (.vertex 1) [
            .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4521)]]],
            .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4524)]]],
            .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4527)]]]],
          .node (.vertex 1) [
            .node (.vertex 3) [],
            .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4536)]]],
            .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4545)]]]],
          .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) []], .node
            (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4565)]]]]],
        .node (.vertex 0) [
          .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
          .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
          .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []]]],
      coverPart7,
      .node (.vertex 5) [
        .node (.vertex 0) [
          .node (.vertex 1) [
            .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4594)]]],
            .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4597)]]]],
          .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []]], .node
            (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4600)]]]]],
        coverPart8,
        coverPart9]],
    .node (.vertex 2) [coverPart10, coverPart25, coverPart26],
    coverPart27]

theorem tree_ok : checkTree spec [] tree = true := by
  tree_decide using part_0_1_ok, part_0_2_1_ok, part_0_2_2_ok, part_1_0_ok, part_1_1_ok,
    part_1_2_ok, part_2_ok

end Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees
