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

/-! # Two-side-upper cover, part 1

Subtrees of the cover `tree` of `Heilbronn.Nine.SixBoundary.TwoSideUpperModel` (2502 certificate
terms), each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees

open Heilbronn.CertificateData
open Cover Model

/-- A subtree of the cover (1301 certificate terms). -/
noncomputable def coverPart8 : Cover.Tree Split :=
  .node (.vertex 0) [
    .node (.vertex 1) [
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4531)]]],
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4532)]]]],
    .node (.vertex 1) [
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4555)]]],
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4557)]]]],
    .node (.vertex 1) [
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4582)]]],
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4585)]]]]]

theorem part_0_2_1_ok : checkTree spec (pathFacts spec [] [(.vertex 7, 0), (.vertex 2, 2), (.vertex
  5, 1)]) coverPart8 = true := by
  tree_decide

/-- A subtree of the cover (1201 certificate terms). -/
noncomputable def coverPart9 : Cover.Tree Split :=
  .node (.vertex 0) [
    .node (.vertex 1) [
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4523)]]],
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4526)]]],
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4529)]]]],
    .node (.vertex 1) [
      .node (.vertex 3) [],
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4541)]]],
      .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4550)]]]],
    .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) []], .node
      (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4573)]]]]]

theorem part_0_2_2_ok : checkTree spec (pathFacts spec [] [(.vertex 7, 0), (.vertex 2, 2), (.vertex
  5, 2)]) coverPart9 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees
