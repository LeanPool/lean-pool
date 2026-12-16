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
public import LeanPool.Heilbronn.Common.DataReader

/-! # Two-side-upper cover, part 0

Subtrees of the cover `tree` of `Heilbronn.Nine.SixBoundary.TwoSideUpperModel` (2229 certificate
terms), each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees

open Heilbronn.CertificateData

open Cover Model

/-- A subtree of the cover (2229 certificate terms). -/
noncomputable def coverPart7 : Cover.Tree Split :=
  .node (.vertex 5) [
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert
        (certificate4591)]]], .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []]]],
      .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []]], .node
        (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []]]]],
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert
        (certificate4530)]]], .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []]]],
      .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert
        (certificate4553)]]], .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []]]],
      .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert
        (certificate4579)]]], .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []]]]],
    .node (.vertex 0) [
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4522)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4525)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4528)]]]],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4539)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4548)]]]],
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) []], .node
        (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4570)]]]]]]

theorem part_0_1_ok : checkTree spec (pathFacts spec [] [(.vertex 7, 0), (.vertex 2, 1)]) coverPart7
    = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees
