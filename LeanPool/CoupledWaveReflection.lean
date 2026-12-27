/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Attainment
public import LeanPool.CoupledWaveReflection.Basic
public import LeanPool.CoupledWaveReflection.Evolution
public import LeanPool.CoupledWaveReflection.Falsification
public import LeanPool.CoupledWaveReflection.Interface

/-!
# Coupled two-medium wave reflection: interface matching, attained reflected and transmitted packets, flux conservation, and total-reflection limits

Source: url:https://github.com/malahydeal/lean-pool/tree/16535624e5a367b17ad7c9af7dd459028123bde0/LeanPool/CoupledWaveReflection
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.CoupledWaveReflection.evolution_linear_reversible`,
  `LeanPool.CoupledWaveReflection.finite_propagation_arrival`,
  `LeanPool.CoupledWaveReflection.segment_energy_balance`,
  `LeanPool.CoupledWaveReflection.interface_continuity_unique`,
  `LeanPool.CoupledWaveReflection.reflection_transmission_derived`,
  `LeanPool.CoupledWaveReflection.energy_flux_interface`,
  `LeanPool.CoupledWaveReflection.no_reflection_iff_matched`,
  `LeanPool.CoupledWaveReflection.sign_regimes`,
  `LeanPool.CoupledWaveReflection.energy_fractions_partition`,
  `LeanPool.CoupledWaveReflection.total_reflection_limits`,
  `LeanPool.CoupledWaveReflection.identifiability_ratio`,
  `LeanPool.CoupledWaveReflection.steady_mode_attained`,
  `LeanPool.CoupledWaveReflection.packet_reflection_attained`,
  `LeanPool.CoupledWaveReflection.falsification_kill_criteria`,
  `LeanPool.CoupledWaveReflection.capstone_coupled_wave_reflection`
Tags: mathematical-physics, wave-equation, interface, falsification
MSC: 35L05, 82B20
-/

/-! ## Shift and scattering

The formal model stipulates two rational impedances and a one-site bulk shift.
At the interface an event pairs pre-step incoming and post-step outgoing
amplitudes to match pressure and velocity. The mass, stiffness and equal-speed
picture motivates these choices.

The one-sided matching and energy laws reuse `LeanPool.BounceInterface.Interface`.
The two-sided update gives reversible evolution, exact packet arrival and
outgoing packets, and a finite-segment energy balance. For a nonzero
one-sided incident amplitude, the reflected amplitude vanishes exactly at
matched impedance.
-/
