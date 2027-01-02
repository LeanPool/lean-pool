/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit
4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

/-
MIT License

Copyright (c) 2026 G. D. Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-
Gauge and Metric modules adapted from gpartin/LeanGaugeDerivation and
gpartin/LeanMetricDerivation.

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.LatticeDiracDerivation.CompleteDiracDerivation
public import LeanPool.LatticeDiracDerivation.ComplexStructureSelection
public import LeanPool.LatticeDiracDerivation.Gauge.BondLimit
public import LeanPool.LatticeDiracDerivation.Gauge.Continuity
public import LeanPool.LatticeDiracDerivation.Gauge.NativeOverlap
public import LeanPool.LatticeDiracDerivation.Gauge.Nontrivial
public import LeanPool.LatticeDiracDerivation.Gauge.SmoothLimit
public import LeanPool.LatticeDiracDerivation.Gauge.Source
public import LeanPool.LatticeDiracDerivation.Gauge.Split
public import LeanPool.LatticeDiracDerivation.Gauge.SquareEnergy
public import LeanPool.LatticeDiracDerivation.Gauge.TimeCharge
public import LeanPool.LatticeDiracDerivation.Gauge.OperationalCharge
public import LeanPool.LatticeDiracDerivation.Metric.OpticalBridge
public import LeanPool.LatticeDiracDerivation.Metric.OperationalBridge
public import LeanPool.LatticeDiracDerivation.RealToComplexSpinor
public import LeanPool.LatticeDiracDerivation.FieldBridge
public import LeanPool.LatticeDiracDerivation.SpectralTails
public import LeanPool.LatticeDiracDerivation.Metric.PacketReadout
public import LeanPool.LatticeDiracDerivation.Metric.Echo
public import LeanPool.LatticeDiracDerivation.Metric.Synchronization
public import LeanPool.LatticeDiracDerivation.Gauge.TauCetiHolonomy
public import LeanPool.LatticeDiracDerivation.TauCetiComparison
public import LeanPool.LatticeDiracDerivation.Zitterbewegung
public import LeanPool.LatticeDiracDerivation.FiniteStepPacketRecovery
public import LeanPool.LatticeDiracDerivation.PhaseHarmonyAndVelocityVariance
public import LeanPool.LatticeDiracDerivation.ZitterProjectiveCycle

/-!
# Free linearized Dirac sector from a reciprocal C19 lattice action

Source: url:https://github.com/gpartin/LeanDiracDerivation/tree/50fb939b16d7092fdbeb38a9e9671ecf05ca2ff2
Authors: G. D. Partin
Status: verified
Main declarations: `LeanDirac.complete_dirac_derivation`,
  `LeanDirac.substrate_action_mode_to_free_dirac`,
  `LeanDirac.substrate_transverse_action_compatibility`, `LeanDirac.periodic_modal_action_hessian`,
  `LeanDirac.cubical_vector_bivector_isometry`, `LeanDirac.kinetic_metric_classification`,
  `LeanDirac.equal_inherited_metric_forces_B_one`, `LeanDirac.reference_radial_response`,
  `LeanDirac.cubical_flavor_classification`, `LeanDirac.lorentz_spin_half_from_native_action`,
  `LeanDirac.complete_covariant_observables`, `LeanDirac.covariant_observable_fierz_completeness`,
  `LeanDirac.covariant_observable_on_shell_pauli_lubanski_spin_half`,
  `LeanDirac.free_fermion_no_global_exact_local_oriented_root`,
  `LeanDirac.free_fermion_absolute_energy_scale_not_selected`, `LeanDirac.realCube_spin_half`,
  `LeanDirac.realCube_dirac_trajectory_iff`, `LeanDirac.cube_commutant_classification`,
  `LeanDirac.cube_complex_sphere`, `LeanDirac.cube_two_generators`,
  `LeanDirac.cube_sphere_trajectory`, `LeanDirac.cube_no_preferred_unit`,
  `LeanDirac.cube_oriented_entry`, `LeanGauge.no_section`, `LeanGauge.curved_square`,
  `LeanGauge.native_overlap`, `LeanGauge.cut_gap`, `LeanGauge.identity_variation`,
  `LeanGauge.local_symmetry`, `LeanGauge.discrete_continuity`, `LeanGauge.smooth_maxwell`,
  `LeanGauge.plane_preserved`, `LeanGauge.rank_bound`, `LeanGauge.Axial.native_density_limit`,
  `LeanGauge.Face.ampere`, `LeanGauge.Face.source_without_matter`, `LeanGauge.Matter.continuity`,
  `LeanGauge.Matter.neutral_mismatch`, `LeanGauge.Matter.mismatch_exists`,
  `LeanGauge.Matter.paired_obstruction`, `LeanGauge.Matter.regional_balance`,
  `LeanGauge.Matter.closed_detector_balance`, `LeanGauge.Matter.zero_readout_has_zero_boundary`,
  `LeanMetric.LocalTensor.opticalMetric`, `LeanMetric.LocalTensor.rotatingBackground`,
  `LeanMetric.LocalTensor.realized`, `LeanMetric.LocalTensor.speedLimit`,
  `LeanMetric.LocalTensor.vacuumLimit`, `LeanDirac.positive_packet_convergence`,
  `LeanMetric.Timing.c19_radar`, `LeanMetric.operational_metric_tensor_eq`,
  `LeanMetric.operational_metric_signature`, `LeanMetric.Echo.clock_return`,
  `LeanMetric.Echo.twoLegs`, `LeanGauge.TauCetiHolonomy.native_phase_coboundary`,
  `LeanGauge.TauCetiHolonomy.native_phase_class_invariant`,
  `LeanGauge.TauCetiHolonomy.native_phase_closed_holonomy`,
  `LeanGauge.TauCetiHolonomy.curved_holonomy_nonidentity`,
  `LeanGauge.TauCetiHolonomy.curved_class_nontrivial`,
  `LeanDirac.TauCetiComparison.finite_native_fields`,
  `LeanDirac.TauCetiComparison.positive_phase_preimage`,
  `LeanDirac.TauCetiComparison.positive_slash`,
  `LeanDirac.TauCetiComparison.both_native_hamiltonians`,
  `LeanDirac.TauCetiComparison.moving_native_witness`,
  `LeanDirac.Zitterbewegung.periodic_rest_action`, `LeanDirac.Zitterbewegung.rest_eigenbranches`,
  `LeanDirac.Zitterbewegung.density_one`, `LeanDirac.Zitterbewegung.pure_branch_currents_zero`,
  `LeanDirac.Zitterbewegung.velocity_cross_term`, `LeanDirac.Zitterbewegung.trajectory_derivative`,
  `LeanDirac.Zitterbewegung.position_derivative`,
  `LeanDirac.Zitterbewegung.frequency_and_amplitude`,
  `LeanDirac.FiniteStepPacketRecovery.normalized_finite_fourier_basis_orthonormal`,
  `LeanDirac.FiniteStepPacketRecovery.normalized_finite_fourier_basis_translation_phase`,
  `LeanDirac.FiniteStepPacketRecovery.character_packet_current_preserved`,
  `LeanDirac.FiniteStepPacketRecovery.native_mode_recurrence`,
  `LeanDirac.FiniteStepPacketRecovery.native_phase_finite_step_error`,
  `LeanDirac.FiniteStepPacketRecovery.native_mode_component_error`,
  `LeanDirac.FiniteStepPacketRecovery.periodic_packet_pointwise_error`,
  `LeanDirac.FiniteStepPacketRecovery.periodic_packet_moving_occupied_mode`,
  `LeanDirac.FiniteStepPacketRecovery.framed_tangent_density_preserved`,
  `LeanDirac.FiniteStepPacketRecovery.framed_current_is_velocity_moment`,
  `LeanDirac.FiniteStepPacketRecovery.periodic_native_scalar_packet_position`,
  `LeanDirac.FiniteStepPacketRecovery.periodic_amplitudes_follow_recurrence`,
  `LeanDirac.FiniteStepPacketRecovery.tangent_readout_current_preserved`,
  `LeanDirac.PhaseHarmony.transport_phase_rate_eq_mass_sq_div_energy`,
  `LeanDirac.PhaseHarmony.transport_clock_ratio_sqrt`,
  `LeanDirac.PhaseHarmony.transport_energy_clock_reciprocity`,
  `LeanDirac.PhaseHarmony.directional_group_phase_reciprocity`,
  `LeanDirac.PhaseHarmony.three_four_five_clock_control`,
  `LeanDirac.PhaseHarmony.longitudinal_operator_square`,
  `LeanDirac.PhaseHarmony.longitudinal_variance_is_clock_square`,
  `LeanDirac.PhaseHarmony.normalized_longitudinal_rms_is_clock_ratio`,
  `LeanDirac.PhaseHarmony.normalized_native_readout_rms_is_clock`,
  `LeanDirac.Zitterbewegung.one_cycle_negates`, `LeanDirac.Zitterbewegung.two_cycles_return`,
  `LeanDirac.Zitterbewegung.observables_return`, `LeanDirac.Zitterbewegung.half_cycle_not_return`,
  `LeanDirac.Zitterbewegung.both_copy_two_pi_endpoints`,
  `LeanDirac.Zitterbewegung.both_copy_four_pi_endpoints`,
  `LeanDirac.Zitterbewegung.same_spatial_spin_on_rest_branches`
Tags: mathematical-physics, dirac-operator, clifford-algebra, lattice, fourier-analysis
MSC: 81Q05, 15A66, 65M06, 81R20
-/


/-
Upstream license for the imported material

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

@[expose] public section
