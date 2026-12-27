/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Basic
public import LeanPool.SeriesParallelCompanion.Network
public import LeanPool.SeriesParallelCompanion.Moments
public import LeanPool.SeriesParallelCompanion.Obstruction
public import LeanPool.SeriesParallelCompanion.Falsification
public import LeanPool.SeriesParallelCompanion.Independence

/-!
# Effective resistance of sequential series-parallel circuits

Source: url:https://github.com/malahydeal/lean-pool/tree/6a7b64e2a6b961ce4480461255cfb6fee099226d/LeanPool/SeriesParallelCompanion
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.SeriesParallelCompanion.attachmentResistance_injective`,
  `LeanPool.SeriesParallelCompanion.card_attachmentResistances`,
  `LeanPool.SeriesParallelCompanion.card_attachmentResistances_gt`,
  `LeanPool.SeriesParallelCompanion.resistance_pos`,
  `LeanPool.SeriesParallelCompanion.resistance_le_m1`,
  `LeanPool.SeriesParallelCompanion.one_div_resistance_le_conductanceSum`,
  `LeanPool.SeriesParallelCompanion.dual_resistance`,
  `LeanPool.SeriesParallelCompanion.scale_resistance_moment`,
  `LeanPool.SeriesParallelCompanion.resistance_monotone_operations`,
  `LeanPool.SeriesParallelCompanion.m1_sq_le_count_mul_m2`,
  `LeanPool.SeriesParallelCompanion.moment_log_convex_with_cubic`,
  `LeanPool.SeriesParallelCompanion.power_mean_chain`,
  `LeanPool.SeriesParallelCompanion.two_leaf_obstruction_identity`,
  `LeanPool.SeriesParallelCompanion.equal_leaf_attainment`,
  `LeanPool.SeriesParallelCompanion.sharp_resistance_bounds_attained`,
  `LeanPool.SeriesParallelCompanion.unrealizable_moment_triples`,
  `LeanPool.SeriesParallelCompanion.moments_and_resistance_do_not_identify`,
  `LeanPool.SeriesParallelCompanion.capstone_series_parallel_companion`,
  `LeanPool.SeriesParallelCompanion.effective_resistance_representation_independence`,
  `LeanPool.SeriesParallelCompanion.effective_resistance_scale_independence`,
  `LeanPool.SeriesParallelCompanion.resistance_equality_attainment_characterization`
Tags: mathematical-physics, electrical-networks, identifiability
MSC: 94C05, 26D15
-/

/-!
# Effective resistance of sequential series-parallel circuits

The main results count the distinct effective resistances obtained by sequentially
attaching unit resistors, with an exact upper-tail formula at integer thresholds.
A circuit's resistance identifies its attachment history in this family.

The library also develops resistance bounds, reciprocal duality, and
non-identifiability for arbitrary rational leaf values. Equal resistance permits branch
substitution. The normalized resistance and conductance are scale-invariant, and the
extremal bounds characterize networks containing only one kind of join. Its leaf-moment bounds are
inequalities for sums over leaves of one circuit. The effective-resistance counts
use the specified family of sequential unit attachments.

For unit circuits, dual inversion is Theorem 2.1 of Mehdi Nikopour Deilami and Bohdan
Zhelyabovskyy, *On the Average Resistance of n-circuits* (arXiv:2410.07261v2). Fierthraix's
MIT formalization of the distinct unordered-circuit moment question is background.
-/
