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
public import LeanPool.ShortBinaryCodes.LayersSolution
public import LeanPool.ShortBinaryCodes.MissedSolution
public import LeanPool.ShortBinaryCodes.GeometrySolution
public import LeanPool.ShortBinaryCodes.RecoverySolution
public import LeanPool.ShortBinaryCodes.RanksSolution
public import LeanPool.ShortBinaryCodes.Edge32
public import LeanPool.ShortBinaryCodes.ExactRange
public import LeanPool.ShortBinaryCodes.Vacuity

/-!
# Binary codes of lengths 31 and 32 and sharp bounds for three allowed weights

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
  `LeanPool.ShortBinaryCodes.Layers.Design32.point_design`,
  `LeanPool.ShortBinaryCodes.Layers.Design32.pair_design`,
  `LeanPool.ShortBinaryCodes.Layers.Design32.triple_design`,
  `LeanPool.ShortBinaryCodes.Layers.Design32.intersection_numbers`,
  `LeanPool.ShortBinaryCodes.Layers.Design32.split12_count`,
  `LeanPool.ShortBinaryCodes.Layers.Design32.split16_count`,
  `LeanPool.ShortBinaryCodes.Layers.Design32.split20_count`,
  `LeanPool.ShortBinaryCodes.Layers.Design32.span_minimum`,
  `LeanPool.ShortBinaryCodes.Layers.Mass32.nearest_counts`,
  `LeanPool.ShortBinaryCodes.Layers.Odd32.all_odd`,
  `LeanPool.ShortBinaryCodes.Layers.Deep32.distribution`,
  `LeanPool.ShortBinaryCodes.Layers.Deep32.quotient_counts`,
  `LeanPool.ShortBinaryCodes.Layers.Deep32.deepest`,
  `LeanPool.ShortBinaryCodes.Layers.Deep32.deepest_count`,
  `LeanPool.ShortBinaryCodes.Layers.Hit32.joint_count`,
  `LeanPool.ShortBinaryCodes.Layers.Hit32.complete`,
  `LeanPool.ShortBinaryCodes.Layers.Hit32.spectrum`,
  `LeanPool.ShortBinaryCodes.Layers.Hit32.zero_criterion`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.all_hyperplanes`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.cover_bound`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.extendible`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.no_constant`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.one_or_two`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.five_classes`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.nine_classes`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.classification`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.catalogue`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.labelled`,
  `LeanPool.ShortBinaryCodes.Layers.Hyper32.boundary`,
  `LeanPool.ShortBinaryCodes.Layers.Peer32.degrees`,
  `LeanPool.ShortBinaryCodes.Missed.classification`, `LeanPool.ShortBinaryCodes.Missed.gap_iff`,
  `LeanPool.ShortBinaryCodes.Missed.positions`, `LeanPool.ShortBinaryCodes.Missed.triple_test`,
  `LeanPool.ShortBinaryCodes.Missed.mass`, `LeanPool.ShortBinaryCodes.Missed.mass_by_type`,
  `LeanPool.ShortBinaryCodes.Missed.mass_by_triple`, `LeanPool.ShortBinaryCodes.Missed.weights`,
  `LeanPool.ShortBinaryCodes.Missed.enumerator`, `LeanPool.ShortBinaryCodes.Missed.radius`,
  `LeanPool.ShortBinaryCodes.Missed.farthest`, `LeanPool.ShortBinaryCodes.Missed.farthest_count`,
  `LeanPool.ShortBinaryCodes.Missed.last_pair`, `LeanPool.ShortBinaryCodes.Missed.penultimate`,
  `LeanPool.ShortBinaryCodes.Missed.layer_count`,
  `LeanPool.ShortBinaryCodes.Geometry.inhabited_graph`,
  `LeanPool.ShortBinaryCodes.Geometry.swap_criterion`,
  `LeanPool.ShortBinaryCodes.Geometry.within_components`,
  `LeanPool.ShortBinaryCodes.Geometry.connected`, `LeanPool.ShortBinaryCodes.Geometry.bipartite`,
  `LeanPool.ShortBinaryCodes.Geometry.core_chart`, `LeanPool.ShortBinaryCodes.Geometry.core_size`,
  `LeanPool.ShortBinaryCodes.Geometry.core_weight`,
  `LeanPool.ShortBinaryCodes.Geometry.component_core`,
  `LeanPool.ShortBinaryCodes.Geometry.core_within`, `LeanPool.ShortBinaryCodes.Geometry.part_count`,
  `LeanPool.ShortBinaryCodes.Geometry.arcs`, `LeanPool.ShortBinaryCodes.Geometry.diameter_bound`,
  `LeanPool.ShortBinaryCodes.Geometry.opposite_vertex`,
  `LeanPool.ShortBinaryCodes.Geometry.opposite_iff`,
  `LeanPool.ShortBinaryCodes.Geometry.opposite_across`,
  `LeanPool.ShortBinaryCodes.Geometry.meet_far`, `LeanPool.ShortBinaryCodes.Geometry.reverse_edge`,
  `LeanPool.ShortBinaryCodes.Geometry.symmetry_count`,
  `LeanPool.ShortBinaryCodes.Geometry.coordinate_iff`,
  `LeanPool.ShortBinaryCodes.Geometry.distance_profile`,
  `LeanPool.ShortBinaryCodes.Geometry.second_split`,
  `LeanPool.ShortBinaryCodes.Geometry.unequal_intersections`,
  `LeanPool.ShortBinaryCodes.Recovery.character_test`,
  `LeanPool.ShortBinaryCodes.Recovery.odd_failure`, `LeanPool.ShortBinaryCodes.Recovery.criterion`,
  `LeanPool.ShortBinaryCodes.Recovery.recognition`,
  `LeanPool.ShortBinaryCodes.Recovery.strict_cutoff`,
  `LeanPool.ShortBinaryCodes.Recovery.strict_distance`, `LeanPool.ShortBinaryCodes.Recovery.span`,
  `LeanPool.ShortBinaryCodes.Recovery.dimension`,
  `LeanPool.ShortBinaryCodes.Recovery.classification`,
  `LeanPool.ShortBinaryCodes.Recovery.scalar_test`, `LeanPool.ShortBinaryCodes.Recovery.spectrum`,
  `LeanPool.ShortBinaryCodes.Recovery.realization`,
  `LeanPool.ShortBinaryCodes.Recovery.inequivalent`,
  `LeanPool.ShortBinaryCodes.Recovery.multiplicity`,
  `LeanPool.ShortBinaryCodes.Recovery.parent_count`,
  `LeanPool.ShortBinaryCodes.Recovery.unique_mass`,
  `LeanPool.ShortBinaryCodes.Recovery.ambiguous_mass`,
  `LeanPool.ShortBinaryCodes.Recovery.span_cover`, `LeanPool.ShortBinaryCodes.Recovery.deep_iff`,
  `LeanPool.ShortBinaryCodes.Recovery.deep_counts`, `LeanPool.ShortBinaryCodes.Recovery.leaders`,
  `LeanPool.ShortBinaryCodes.Recovery.all_leaders`, `LeanPool.ShortBinaryCodes.Recovery.zero_case`,
  `LeanPool.ShortBinaryCodes.Ranks.projection`,
  `LeanPool.ShortBinaryCodes.Ranks.light_multiplicity`,
  `LeanPool.ShortBinaryCodes.Ranks.two_moments`, `LeanPool.ShortBinaryCodes.Ranks.quotient`,
  `LeanPool.ShortBinaryCodes.Ranks.generate`, `LeanPool.ShortBinaryCodes.Ranks.drop_two`,
  `LeanPool.ShortBinaryCodes.Ranks.interval31`, `LeanPool.ShortBinaryCodes.Ranks.gap_at_five`,
  `LeanPool.ShortBinaryCodes.Ranks.restrict_rank`, `LeanPool.ShortBinaryCodes.Ranks.spectrum32`,
  `LeanPool.ShortBinaryCodes.Ranks.threshold32`, `LeanPool.ShortBinaryCodes.Ranks.spectrum31`,
  `LeanPool.ShortBinaryCodes.Ranks.extremal31`,
  `LeanPool.ShortBinaryCodes.General.Edge32.collision`,
  `LeanPool.ShortBinaryCodes.General.dimension_obstruction`,
  `LeanPool.ShortBinaryCodes.General.cubic_divisibility`,
  `LeanPool.ShortBinaryCodes.General.length32`, `LeanPool.ShortBinaryCodes.General.length40`,
  `LeanPool.ShortBinaryCodes.General.length96`, `LeanPool.ShortBinaryCodes.General.ruledOut`,
  `LeanPool.ShortBinaryCodes.General.Pairs.maximum`,
  `LeanPool.ShortBinaryCodes.General.Pairs.spectrum`
Tags: coding-theory, binary-codes, weight-distributions, block-designs, symmetry, character-sums
MSC: 94B05, 05B25, 05B05
-/
