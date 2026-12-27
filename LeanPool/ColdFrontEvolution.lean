/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Attainment
public import LeanPool.ColdFrontEvolution.Basic
public import LeanPool.ColdFrontEvolution.Evolution
public import LeanPool.ColdFrontEvolution.Interface
public import LeanPool.ColdFrontEvolution.Measured

/-!
# Cold-front reflection on a rational lattice: packet attainment and observational witnesses

Source: url:https://github.com/malahydeal/lean-pool/tree/42681c437098c5e6e80459059515fe42d8863606/LeanPool/ColdFrontEvolution
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.ColdFrontEvolution.interface_matching_unique`,
  `LeanPool.ColdFrontEvolution.evolve_outgoing`, `LeanPool.ColdFrontEvolution.no_early_signal`,
  `LeanPool.ColdFrontEvolution.invEvolve_evolve`, `LeanPool.ColdFrontEvolution.segmentEnergy_step`,
  `LeanPool.ColdFrontEvolution.packet_reflection_attainment`,
  `LeanPool.ColdFrontEvolution.packet_energy_split`,
  `LeanPool.ColdFrontEvolution.steady_stream_attainment`,
  `LeanPool.ColdFrontEvolution.target_reflection_attainment`,
  `LeanPool.ColdFrontEvolution.reflection_sign_attainment`,
  `LeanPool.ColdFrontEvolution.a3667_evolved_window`,
  `LeanPool.ColdFrontEvolution.rxcj_evolved_sign_open`,
  `LeanPool.ColdFrontEvolution.evolved_front_ordering`,
  `LeanPool.ColdFrontEvolution.falsification_thresholds_sharp`,
  `LeanPool.ColdFrontEvolution.capstone_cold_front_evolution`
Tags: mathematical-physics, scattering, discrete-dynamics, attainment, interval-arithmetic
MSC: 81Q05, 35P25
-/

/-! ## Model and scope

The light and dense fields shift one site per step in their respective lattice
coordinates. Sharp matching uses the existing BounceInterface laws at
`z = c * q`. In an acoustic interpretation `Z = ρv` gives `q` as the
wave-speed ratio. The temperature-based model assumes `q ^ 2` is the
temperature ratio. Physical speeds additionally depend on how lattice sites
and steps are measured.

The measured-box results concern the reflected ratio of an attained unit
packet. The rounded boxes contain rational observational points. The three
RXCJ0352 signed outcomes also have exact rational input temperature pairs
strictly inside the published intervals. The dense-side input for any
prescribed outgoing light-side target is stated as a steady-stream corollary.

The project is conditional on the rational update. Its realization by an
observed cold front remains open.
-/
