/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block27

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperModel

/-! # Two-side-upper cover, part 2

Subtrees of the cover `tree` of `Heilbronn.Nine.SixBoundary.TwoSideUpperModel` (1625 certificate
terms), each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees

open Heilbronn.CertificateData
open Cover Model

/-- A subtree of the cover (1625 certificate terms). -/
noncomputable def coverPart10 : Cover.Tree Split :=
  .node (.vertex 5) [
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4534)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4535)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4543)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4544)]]]],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4562)]], .node
          (.vertex 4) [.node (.vertex 6) [.cert (certificate4564)]]]]],
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4533)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4542)]]]],
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) []], .node
        (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4559)]]]]]]

theorem part_1_0_ok : checkTree spec (pathFacts spec [] [(.vertex 7, 1), (.vertex 2, 0)])
  coverPart10
  = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees
