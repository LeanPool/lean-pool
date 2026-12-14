/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block27

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperModel

/-! # Two-side-upper cover, part 4

Subtrees of the cover `tree` of `Heilbronn.Nine.SixBoundary.TwoSideUpperModel` (1976 certificate
terms), each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees

open Heilbronn.CertificateData
open Cover Model

/-- A subtree of the cover (1976 certificate terms). -/
noncomputable def coverPart26 : Cover.Tree Split :=
  .node (.vertex 5) [
    .node (.vertex 0) [
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4593)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4596)]]]],
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) []]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4599)]]]]],
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) []],
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4554)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4556)]]]],
      .node (.vertex 1) [
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4581)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4584)]]]]],
    .node (.vertex 0) [
      .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4540)]]],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4549)]]]],
      .node (.vertex 1) [
        .node (.vertex 3) [],
        .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []],
        .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) []], .node (.vertex 4) [.node
          (.vertex 6) [.cert (certificate4572)]]]]]]

theorem part_1_2_ok : checkTree spec (pathFacts spec [] [(.vertex 7, 1), (.vertex 2, 2)])
  coverPart26
  = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees
