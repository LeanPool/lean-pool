/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle
-/

module

public import LeanPool.SectorReadout.Basic
public import LeanPool.SectorReadout.ChainStability
public import LeanPool.SectorReadout.CoupledReadout
public import LeanPool.SectorReadout.Fields
public import LeanPool.SectorReadout.Intervals
public import LeanPool.SectorReadout.Inversion

/-!
# Sector readout identifiability, exact interval precision, and coupled minimizers in readout coordinates

Source: url:https://github.com/malahydeal/lean-pool/tree/b4beb915159838d370f4de680dbc3b8afe5e19df/LeanPool/SectorReadout
Authors: Joseph Bolle
Status: verified
Main declarations: `LeanPool.SectorReadout.constant_readout_minimizes_all_lengths_iff`,
  `LeanPool.SectorReadout.triple_consistent_iff`,
  `LeanPool.SectorReadout.any_channel_determines_triple`,
  `LeanPool.SectorReadout.sectorProduct_eq_iff`,
  `LeanPool.SectorReadout.sum_product_unordered_unique`, `LeanPool.SectorReadout.sectorGap_pos_iff`,
  `LeanPool.SectorReadout.readout_interval_exact`,
  `LeanPool.SectorReadout.precision_width_sectorA_iff`,
  `LeanPool.SectorReadout.tolerance_pair_obstruction`,
  `LeanPool.SectorReadout.varying_profile_all_channels`,
  `LeanPool.SectorReadout.coupling_zero_readout_iff`,
  `LeanPool.SectorReadout.coupled_energy_transport_sectorA`,
  `LeanPool.SectorReadout.constant_readout_profile_minimizes`,
  `LeanPool.SectorReadout.readout_phase_threshold_iff`,
  `LeanPool.SectorReadout.euler_lagrange_readout_transfer`,
  `LeanPool.SectorReadout.constant_readout_minimizes_of_supporting_line`
Tags: mathematical-physics, density, identifiability
MSC: 81Q05, 35P25
-/
