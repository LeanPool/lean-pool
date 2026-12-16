/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block16

public import LeanPool.Heilbronn.Nine.SixBoundary.OppositeCapModel
public import LeanPool.Heilbronn.Common.DataReader
public import LeanPool.Heilbronn.Nine.SixBoundary.OppositeCapTrees.Sharp

/-! # Opposite-cap cover

The cover `tree` of `Heilbronn.Nine.SixBoundary.OppositeCapModel` (2605 certificate terms in 15
leaves): checked by `tree_decide`. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryOppositeCapCompletion.Trees

open Heilbronn.CertificateData

open Cert Cert.Expr Cover Model

/-- The word cover. -/
noncomputable def tree : Cover.Tree Split :=
  .node (.vertex 4) [
    .node (.vertex 5) [
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2964)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2965)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2962)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2959)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]]]],
      .node (.vertex 0) [.node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) [.node (.vertex
        6) [.node (.vertex 7) [.cert (certificate2957)]]]]]]],
    .node (.vertex 5) [
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) []]], .node
            (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2966)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2963)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [.node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) [.node (.vertex
        6) [.node (.vertex 7) [.closed 1]]], .node (.vertex 3) [.node (.vertex 6) []], .node
        (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [.node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) [.node (.vertex
        6) [.node (.vertex 7) [.cert (certificate2958)]]]]]]],
    .node (.vertex 5) [
      .node (.vertex 0) [],
      .node (.vertex 0) [],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []], .node (.vertex 2) [.node
          (.vertex 3) []], .node (.vertex 2) [.node (.vertex 3) []]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
          .node (.vertex 2) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
          .node (.vertex 2) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2956)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3) [.node
            (.vertex 6) []], .node (.vertex 3) [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []]],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) [], .node (.vertex 3) [], .node
          (.vertex 3) []]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2955)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 2) []],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []]],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex
          7) [.cert (certificate2954)]]]]]]],
    .node (.vertex 5) [
      .node (.vertex 0) [],
      .node (.vertex 0) [],
      .node (.vertex 0) [.node (.vertex 1) [], .node (.vertex 1) [], .node (.vertex 1) []],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []], .node (.vertex 2) [.node
          (.vertex 3) []]],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) [], .node (.vertex 3) [], .node
          (.vertex 3) []], .node (.vertex 2) [.node (.vertex 3) [], .node (.vertex 3) [], .node
          (.vertex 3) []]],
        .node (.vertex 1) [
          .node (.vertex 2) [.node (.vertex 3) [], .node (.vertex 3) [], .node (.vertex 3) []],
          .node (.vertex 2) [.node (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert
            (certificate2953)]]], .node (.vertex 3) [.node (.vertex 6) []], .node (.vertex 3)
            [.node (.vertex 6) []]]]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 2) [], .node (.vertex 2) []],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []], .node (.vertex 2) [.node
          (.vertex 3) []]],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []], .node (.vertex 2) [.node
          (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert (certificate2952)]]]]]]],
    .node (.vertex 5) [
      .node (.vertex 0) [],
      .node (.vertex 0) [],
      .node (.vertex 0) [.node (.vertex 1) [], .node (.vertex 1) [], .node (.vertex 1) []],
      .node (.vertex 0) [.node (.vertex 1) [.node (.vertex 2) [], .node (.vertex 2) []], .node
        (.vertex 1) [.node (.vertex 2) [], .node (.vertex 2) []], .node (.vertex 1) [.node
        (.vertex 2) [], .node (.vertex 2) []]],
      .node (.vertex 0) [
        .node (.vertex 1) [.node (.vertex 2) [], .node (.vertex 2) []],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []], .node (.vertex 2) [.node
          (.vertex 3) []]],
        .node (.vertex 1) [.node (.vertex 2) [.node (.vertex 3) []], .node (.vertex 2) [.node
          (.vertex 3) [.node (.vertex 6) [.node (.vertex 7) [.cert (certificate2951)]]]]]]]]

theorem tree_ok : checkTree spec [] tree = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryOppositeCapCompletion.Trees
