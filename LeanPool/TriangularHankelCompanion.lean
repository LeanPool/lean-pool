/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Basic
public import LeanPool.TriangularHankelCompanion.Falsification
public import LeanPool.TriangularHankelCompanion.Grid
public import LeanPool.TriangularHankelCompanion.Hankel
public import LeanPool.TriangularHankelCompanion.Perturbation
public import LeanPool.TriangularHankelCompanion.Regimes

/-!
# Hankel determinants and geometric perturbations of two-state rational transfers

Source: url:https://github.com/malahydeal/lean-pool/tree/dc523ae9720e0567eff9f1dbb0427a4f3d893af1/LeanPool/TriangularHankelCompanion
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.TriangularHankelCompanion.moment_recurrence`,
  `LeanPool.TriangularHankelCompanion.hankel2_evolution`,
  `LeanPool.TriangularHankelCompanion.hankel2_formula`,
  `LeanPool.TriangularHankelCompanion.hankel3_eq_zero`,
  `LeanPool.TriangularHankelCompanion.hankel3_add_geometric`,
  `LeanPool.TriangularHankelCompanion.hankel3_add_geometric_zero_iff`,
  `LeanPool.TriangularHankelCompanion.hankel2_pos_of_physical`,
  `LeanPool.TriangularHankelCompanion.hankel2_eq_zero_iff`,
  `LeanPool.TriangularHankelCompanion.attainment_three_regimes`,
  `LeanPool.TriangularHankelCompanion.sharp_quarter_bound`,
  `LeanPool.TriangularHankelCompanion.moments_monotone_in_size`,
  `LeanPool.TriangularHankelCompanion.moments_monotone_in_shunt_conductance`,
  `LeanPool.TriangularHankelCompanion.swap_nonidentifiability`,
  `LeanPool.TriangularHankelCompanion.consecutive_windows_identify_product`,
  `LeanPool.TriangularHankelCompanion.triangular_counts`,
  `LeanPool.TriangularHankelCompanion.perturbed_hankel3_formula_sign`,
  `LeanPool.TriangularHankelCompanion.interval_falsification`,
  `LeanPool.TriangularHankelCompanion.capstone_triangular_hankel_companion`,
  `LeanPool.TriangularHankelCompanion.rowStep_ne_shuntStep_seriesStep`,
  `LeanPool.TriangularHankelCompanion.rowStep_ne_seriesStep_shuntStep`,
  `LeanPool.TriangularHankelCompanion.stateDet_rowStep`
Tags: linear-recurrences, hankel-determinants, identifiability
MSC: 15A15, 39A06
-/

/-!
## Rational transfer

The first coordinate of the rational map `(x, y) ↦ (x + s*y, r*x + y)`
satisfies a second-order recurrence. The transfer is dimensionless and the
formalized sequential circuit compositions differ at nonzero cross terms.
Hankel determinants quantify the
effect of injecting geometric modes and which parameters the sequence
determines. Evans and Hendel's circuit-array problem and Fierthraix's
formalization of the resistance sequence provide background.
-/
