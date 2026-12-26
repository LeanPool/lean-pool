/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.ShortSolution
public import LeanPool.ShortBinaryCodes.ExactRange
public import LeanPool.ShortBinaryCodes.Vacuity

/-!
# Optimal binary codes of lengths 31 and 32 and sharp dimensions from weight restrictions

Source: url:https://github.com/Ranbaixin/three-weight-code-involutions/tree/70b018a91c5991613918af09e6b358010a866490/results/short31
Authors: Ranbaixin
Status: verified
Main declarations: `LeanPool.ShortBinaryCodes.General.square_bound`,
  `LeanPool.ShortBinaryCodes.General.length32_pair_criterion`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.optimal`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.spectrum`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.extension_spec`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.selfComplementary`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.extended_spectrum`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.complement_iff`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.two_parents`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.equivalence_criterion`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.four_classes`,
  `LeanPool.ShortBinaryCodes.General.Sharp32.class_size`,
  `LeanPool.ShortBinaryCodes.General.Parent32.short_optimal`,
  `LeanPool.ShortBinaryCodes.General.Parent32.forced`,
  `LeanPool.ShortBinaryCodes.General.Parent32.optimal_parents`,
  `LeanPool.ShortBinaryCodes.General.Group32.parent_automorphisms`,
  `LeanPool.ShortBinaryCodes.General.Group32.complement_automorphisms`,
  `LeanPool.ShortBinaryCodes.General.Group32.parent_count`,
  `LeanPool.ShortBinaryCodes.General.Group32.complement_count`,
  `LeanPool.ShortBinaryCodes.General.Group32.same_group`,
  `LeanPool.ShortBinaryCodes.General.Base31.forced`,
  `LeanPool.ShortBinaryCodes.General.Distance31.optimal`,
  `LeanPool.ShortBinaryCodes.General.Distance31.profile`,
  `LeanPool.ShortBinaryCodes.General.Distance31.parent_iff`,
  `LeanPool.ShortBinaryCodes.General.Distance31.unique_extension`,
  `LeanPool.ShortBinaryCodes.General.Distance31.labelled_bijection`,
  `LeanPool.ShortBinaryCodes.General.Distance31.symmetry`,
  `LeanPool.ShortBinaryCodes.General.Distance31.cyclic_classes`,
  `LeanPool.ShortBinaryCodes.General.Distance31.labelled_per_class`,
  `LeanPool.ShortBinaryCodes.General.Distance31.labelled_count`,
  `LeanPool.ShortBinaryCodes.General.CyclicMass.per_class`,
  `LeanPool.ShortBinaryCodes.General.CyclicMass.all_cyclic`,
  `LeanPool.ShortBinaryCodes.General.Distance31.radius`,
  `LeanPool.ShortBinaryCodes.General.Distance31.deepest_iff`,
  `LeanPool.ShortBinaryCodes.General.Distance31.outer_distances`,
  `LeanPool.ShortBinaryCodes.General.Distance31.farthest_count`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.macWilliams`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.spectrum31`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.spectrum32`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.dual31`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.dual32`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.design31`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.design32`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.hamming`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.packing31`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.packing32`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.radius31`,
  `LeanPool.ShortBinaryCodes.General.BinaryDual.radius32`,
  `LeanPool.ShortBinaryCodes.General.dimension_obstruction`,
  `LeanPool.ShortBinaryCodes.General.cubic_divisibility`,
  `LeanPool.ShortBinaryCodes.General.length32`, `LeanPool.ShortBinaryCodes.General.length40`,
  `LeanPool.ShortBinaryCodes.General.length96`, `LeanPool.ShortBinaryCodes.General.ruledOut`,
  `LeanPool.ShortBinaryCodes.General.Pairs.maximum`,
  `LeanPool.ShortBinaryCodes.General.Pairs.spectrum`
Tags: coding-theory, binary-codes, weight-distributions, block-designs, character-sums
MSC: 94B05, 05B25, 05B05
-/
