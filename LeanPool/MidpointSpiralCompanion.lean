/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MidpointSpiralCompanion.Basic
public import LeanPool.MidpointSpiralCompanion.Evolution
public import LeanPool.MidpointSpiralCompanion.Contraction
public import LeanPool.MidpointSpiralCompanion.Attainment
public import LeanPool.MidpointSpiralCompanion.Falsification
public import LeanPool.MidpointSpiralCompanion.Sequential

/-!
# A conserved center for sequential quadrilateral midpoint sweeps

Source: url:https://github.com/malahydeal/lean-pool/tree/3dca1643ba074ada4759f4f731e3d01339ad31e6/LeanPool/MidpointSpiralCompanion
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.MidpointSpiralCompanion.midpointWindow_recurrence`,
  `LeanPool.MidpointSpiralCompanion.midpointWindow_sweeps`,
  `LeanPool.MidpointSpiralCompanion.sweepCenter_iterSeq`,
  `LeanPool.MidpointSpiralCompanion.sweepCenter_error_bound`,
  `LeanPool.MidpointSpiralCompanion.flipQuad_interior_crossing`,
  `LeanPool.MidpointSpiralCompanion.centroid_iterSim`,
  `LeanPool.MidpointSpiralCompanion.area_iterSim`,
  `LeanPool.MidpointSpiralCompanion.variance_sim_slack`,
  `LeanPool.MidpointSpiralCompanion.edgeEnergy_sim_diag`,
  `LeanPool.MidpointSpiralCompanion.diameter_iterSim_bound`,
  `LeanPool.MidpointSpiralCompanion.centroid_seq_drift`,
  `LeanPool.MidpointSpiralCompanion.variance_seq_slack`,
  `LeanPool.MidpointSpiralCompanion.area_seq_signflip`,
  `LeanPool.MidpointSpiralCompanion.fixed_points_iff`,
  `LeanPool.MidpointSpiralCompanion.attainment_parallelogram_square`,
  `LeanPool.MidpointSpiralCompanion.triangle_midpoint_exact`,
  `LeanPool.MidpointSpiralCompanion.segment_collapse`,
  `LeanPool.MidpointSpiralCompanion.no_escape_centroid_ball`,
  `LeanPool.MidpointSpiralCompanion.nonidentifiability_order`,
  `LeanPool.MidpointSpiralCompanion.capstone_midpoint_spiral_companion`
Tags: geometry, dynamical-systems, identifiability
MSC: 51M04, 37E99
-/

/-!
The four-stroke bridge and weighted-center error bound apply to the sequential
constant-half recurrence on rational quadrilaterals. The sign-flip example
has an interior crossing of nonadjacent edges. The simultaneous diameter
and Varignon area statements concern the simultaneous update.
-/
