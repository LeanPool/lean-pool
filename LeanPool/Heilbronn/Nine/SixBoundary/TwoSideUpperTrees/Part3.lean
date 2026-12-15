/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block27

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperModel

/-! # Two-side-upper cover, part 3

Subtrees of the cover `tree` of `Heilbronn.Nine.SixBoundary.TwoSideUpperModel` (2383 certificate
terms), each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees

open Heilbronn.CertificateData
open Cover Model

/-- A subtree of the cover (2383 certificate terms). -/
noncomputable def coverPart25 : Cover.Tree Split :=
  .node (.vertex 5) [
    .node (.vertex 0) [
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4588)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4590)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) []]]],
      .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node
        (.vertex 4) [.node (.vertex 6) []]], .node (.vertex 3) [.node (.vertex 4) [.node (.vertex
        6) []], .node (.vertex 4) [.node (.vertex 6) []]]]],
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) []],
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4551)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4552)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) []]]],
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4576)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4578)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) []]]]],
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4537)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4538)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4546)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4547)]]]],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.closed 1]], .node (.vertex 4)
          [.node (.vertex 6) [.cert (certificate4569)]]]]]]

theorem part_1_1_ok : checkTree spec (pathFacts spec [] [(.vertex 7, 1), (.vertex 2, 1)])
  coverPart25
  = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees
