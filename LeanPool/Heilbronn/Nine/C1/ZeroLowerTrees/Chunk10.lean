/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block9

public import LeanPool.Heilbronn.Nine.C1.ZeroLowerModel
public import LeanPool.Heilbronn.Common.DataReader
public import LeanPool.Heilbronn.Nine.C1.ZeroLowerTrees.Chunk10Part0
public import LeanPool.Heilbronn.Nine.C1.ZeroLowerTrees.Chunk10Part1
public import LeanPool.Heilbronn.Nine.C1.ZeroLowerTrees.Chunk10Part2

/-! # Zero-lower C1 cover, chunk 10

The cover `coverTree361` of `Heilbronn.Nine.C1.ZeroLowerModel` (8880 certificate terms in 48
  leaves):
the splits above the parts, checked here by `tree_decide`, which takes each part from the theorem of
its module. -/

@[expose] public section

namespace Heilbronn.Nine.C1ZeroLower.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The sign tree of the case `[3, 3, 4, 7]`. -/
noncomputable def coverTree361 : Cover.Tree Split :=
  .node (.tri 0 5 8) [
    .node (.tri 0 5 7) [
      .node (.tri 1 5 7) [
        .node (.tri 0 7 8) [.cert (certificate1224), .node (.tri 3 5 6) [.cert (certificate1225),
          .cert (certificate1226)]],
        .node (.tri 1 6 7) [.cert (certificate1227), .cert (certificate1228)]],
      .node (.tri 4 5 7) [coverTree362, coverTree363]],
    .node (.tri 5 7 8) [
      .node (.tri 1 5 7) [
        .node (.tri 3 5 6) [.cert (certificate1244), .node (.tri 2 5 6) [.cert (certificate1245),
          .cert (certificate1246)]],
        coverTree365],
      .node (.tri 0 7 8) [coverTree366, coverTree367]]]

/-- The cases of chunk 10 with their trees. -/
noncomputable def chunk10 : List (List ℕ × Cover.Tree Split) :=
  [([3, 3, 4, 7], coverTree361)]

theorem chunk10_ok : chunk10.all (fun p => checkTree (spec p.1) [] p.2) = true := by
  tree_decide using tree10_part_0_1_0_ok, tree10_part_0_1_1_ok, tree10_part_1_0_1_ok,
      tree10_part_1_1_0_ok, tree10_part_1_1_1_ok

end Heilbronn.Nine.C1ZeroLower.Trees
