/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block27

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoSideUpperModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Two-side-upper cover, part 5

Subtrees of the cover `tree` of `Heilbronn.Nine.SixBoundary.TwoSideUpperModel` (2207 certificate
terms), each checked by `tree_decide` from the facts known below its path of splits. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees

open Heilbronn.CertificateData

open Cover Model

/-- A subtree of the cover (2207 certificate terms). -/
noncomputable def coverPart27 : Cover.Tree Split :=
  .node (.vertex 2) [
    .node (.vertex 5) [
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) [], .node
          (.vertex 4) []], .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []]],
        .node (.vertex 1) [
          .node (.vertex 3) [],
          .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []],
          .node (.vertex 3) [
            .node (.vertex 4) [.node (.vertex 6) [.cert (certificate4560)], .node (.vertex 6)
              [.cert (certificate4561)]],
            .node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert
              (certificate4563)]]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) []], .node
          (.vertex 3) [.node (.vertex 4) []]],
        .node (.vertex 1) [
          .node (.vertex 3) [],
          .node (.vertex 3) [.node (.vertex 4) []],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [.cert (certificate4560)], .node
            (.vertex 6) [.cert (certificate4558)]]]]]],
    .node (.vertex 5) [
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 3) [
            .node (.vertex 4) [.node (.vertex 6) [.cert (certificate4586)], .node (.vertex 6)
              [.cert (certificate4587)]],
            .node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4589)]]],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []]]],
        .node (.vertex 1) [
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []]],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) []],
        .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []], .node
          (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []]],
        .node (.vertex 1) [
          .node (.vertex 3) [
            .node (.vertex 4) [.node (.vertex 6) [.cert (certificate4574)], .node (.vertex 6)
              [.cert (certificate4575)]],
            .node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4577)]]],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) [], .node
          (.vertex 4) []], .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []]],
        .node (.vertex 1) [
          .node (.vertex 3) [],
          .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []],
          .node (.vertex 3) [
            .node (.vertex 4) [.node (.vertex 6) [.cert (certificate4566)], .node (.vertex 6)
              [.cert (certificate4567)]],
            .node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert
              (certificate4568)]]]]]],
    .node (.vertex 5) [
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4592)]]],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4595)]]]],
        .node (.vertex 1) [
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []]],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4598)]]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) []],
        .node (.vertex 1) [.node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []], .node
          (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []]],
        .node (.vertex 1) [
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4580)]]],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4583)]]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
        .node (.vertex 1) [.node (.vertex 3) [], .node (.vertex 3) [.node (.vertex 4) [], .node
          (.vertex 4) []], .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []]],
        .node (.vertex 1) [
          .node (.vertex 3) [],
          .node (.vertex 3) [.node (.vertex 4) [], .node (.vertex 4) []],
          .node (.vertex 3) [.node (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) []], .node
            (.vertex 4) [.node (.vertex 6) [], .node (.vertex 6) [.cert (certificate4571)]]]]]]]

theorem part_2_ok : checkTree spec (pathFacts spec [] [(.vertex 7, 2)]) coverPart27 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoSideUpper.Trees
