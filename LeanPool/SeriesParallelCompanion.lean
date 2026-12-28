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
Authors: Joseph Bolle, Kai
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
attaching unit resistors. At depth `n`, exactly `2^(n-k)` of those resistances exceed
a natural threshold `k ≤ n`. A circuit's resistance identifies its attachment history
in this family.

For networks with positive rational leaf values, the library proves sharp resistance
bounds, reciprocal duality, and explicit failures of identification by leaf moments.
Equal resistance permits branch substitution, and regrouping valid branches preserves
effective resistance. The normalized resistance and conductance are scale-invariant.
The extremal resistance bounds characterize networks containing only one kind of join.

The leaf-moment bounds apply finite-family Cauchy–Schwarz through Mathlib's
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`. The circuit results determine
the equality cases for the resistance bounds and count distinct resistances
from sequential unit attachments.

For unit circuits, dual inversion is Theorem 2.1 of Mehdi Nikopour Deilami and Bohdan
Zhelyabovskyy, *On the Average Resistance of n-circuits* (arXiv:2410.07261v2). Fierthraix's
MIT formalization of the distinct unordered-circuit moment question is background.
-/
