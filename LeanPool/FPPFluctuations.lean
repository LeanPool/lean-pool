/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/


module

public import LeanPool.FPPFluctuations.Frozen.Curvature.ContDiffTwoSlopeCostOfUseful
public import LeanPool.FPPFluctuations.Frozen.Curvature.CurvatureLimitShapePosHolderOfUseful
public import LeanPool.FPPFluctuations.Frozen.Curvature.EvarianceAndMeanPassageTimeOneThirdOfUseful
public import LeanPool.FPPFluctuations.Frozen.Curvature.MeasureAbsPassageTimeSubGtLeOfUseful
public import LeanPool.FPPFluctuations.Frozen.Lattice.EvariancePassageTimeAsympOfSecondDiffOfAtomLtHalf
public import LeanPool.FPPFluctuations.Frozen.Lattice.EvariancePassageTimeRpowBoundsOfAtomLtHalf
public import LeanPool.FPPFluctuations.Frozen.Lattice.IsC1HolderOnCircleTimeConstantOfAtomLtHalf
public import LeanPool.FPPFluctuations.Frozen.Lattice.MeasureAbsPassageTimeSubGtLeOfBoundsOfAtomLtHalf
public import LeanPool.FPPFluctuations.Frozen.Lattice.PassageTimeOneThirdOfCurvatureBoundsOfAtomLtHalf
public import LeanPool.FPPFluctuations.Frozen.Lattice.PassageTimeScaleRBoundsOfAtomLtHalf
public import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
public import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRUnique
public import LeanPool.FPPFluctuations.Frozen.Lattice.SecondDiffGeOfEvarianceLeOfAtomLtHalf
public import LeanPool.FPPFluctuations.Frozen.LintegralExpRpowPassageTimeLeOfIsPoissonProcess
public import LeanPool.FPPFluctuations.Frozen.LintegralExpRpowPassageTimeLeOfIsWhiteNoise
public import LeanPool.FPPFluctuations.Frozen.VariancePassageTimeLeRpowOfIsPoissonProcess
public import LeanPool.FPPFluctuations.Frozen.VariancePassageTimeLeRpowOfIsWhiteNoise

/-!
# Fluctuations and curvature in planar first-passage percolation

Source: url:https://github.com/scottnarmstrong/FPP-fluctuations/blob/09bbde53f39e608c71b10a8b75eff231efcb7725/paper/planar/planar.pdf
Authors: Scott Armstrong
Status: verified
Main declarations: `FPPFluctuations.lintegral_exp_rpow_passageTime_le_of_isWhiteNoise`,
  `FPPFluctuations.lintegral_exp_rpow_passageTime_le_of_isPoissonProcess`,
  `FPPFluctuations.variance_passageTime_le_rpow_of_isWhiteNoise`,
  `FPPFluctuations.variance_passageTime_le_rpow_of_isPoissonProcess`,
  `FPPLattice.evariance_passageTime_rpow_bounds_of_atom_lt_half`,
  `FPPLattice.isC1HolderOnCircle_timeConstant_of_atom_lt_half`,
  `FPPLattice.passageTime_scaleR_bounds_of_atom_lt_half`,
  `FPPLattice.evariance_passageTime_asymp_of_secondDiff_of_atom_lt_half`,
  `FPPLattice.secondDiff_ge_of_evariance_le_of_atom_lt_half`,
  `FPPLattice.measure_abs_passageTime_sub_gt_le_of_bounds_of_atom_lt_half`,
  `FPPLattice.passageTime_oneThird_of_curvatureBounds_of_atom_lt_half`,
  `FPPCurvature.evariance_and_mean_passageTime_oneThird_of_useful`,
  `FPPCurvature.measure_abs_passageTime_sub_gt_le_of_useful`,
  `FPPCurvature.contDiff_two_slopeCost_of_useful`,
  `FPPCurvature.curvature_limitShape_pos_holder_of_useful`
Tags: first-passage percolation, percolation, limit shape, fluctuations
MSC: 60K35, 60D05, 82B43
-/
