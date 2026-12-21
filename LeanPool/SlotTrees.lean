/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/

module

public import LeanPool.SlotTrees.Branching
public import LeanPool.SlotTrees.Combined
public import LeanPool.SlotTrees.Encoding
public import LeanPool.SlotTrees.ExactCover
public import LeanPool.SlotTrees.Examples
public import LeanPool.SlotTrees.HalfIntegral
public import LeanPool.SlotTrees.Main
public import LeanPool.SlotTrees.Rational
public import LeanPool.SlotTrees.Rescale
public import LeanPool.SlotTrees.Transfer
public import LeanPool.SlotTrees.VolumeLP

/-!
# Slot trees and additive configuration LP gaps

Source: arxiv:2612.24601v1, url:https://github.com/aripatti/slot-trees/tree/c6ed3caefadd7e440031985022c5c1958c379a03
Authors: Artem Ripatti
Status: verified
Main declarations: `SlotTree.main_explicit`, `SlotTree.exact_transfer_real`,
  `SlotTree.half_integral`, `SlotTree.bit_complexity`, `SlotTree.skiving`, `SlotTree.exact_volume`,
  `SlotTree.exact_volume_skiving`
Tags: bin packing, cutting stock, hypergraph matching, integrality gaps
MSC: 90C27, 05C65
-/
