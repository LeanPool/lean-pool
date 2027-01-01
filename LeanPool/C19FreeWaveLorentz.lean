/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Original port from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The rotation revision was
63307b2a2c82d27e4cebdbd56b67887a3b00070f. The window and fixed-boost results
come from 6d9b2df936716af6407c46f2270d62a21c46fede. The paired calibration
and mixed limit were developed here as a separate extension.
The upstream source is licensed under the MIT License.

Vasily Ilin's LeanPool PR #1325 review clarified the statement hypotheses in
2aed9b44bf932740dd5f7acd5b992ac1364e3f91 and shared the chart comparison and phase
proofs and reused the sixth stencil moment results in
e19538f82cda038ad2ec24d4e8ad6874699f0a18. These revisions are retained here.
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

module

public import LeanPool.C19FreeWaveLorentz.FreeWavePhase
public import LeanPool.C19FreeWaveLorentz.FreeWaveDispersion
public import LeanPool.C19FreeWaveLorentz.FreeBoostBand
public import LeanPool.C19FreeWaveLorentz.MassiveWaveCertificate
public import LeanPool.C19FreeWaveLorentz.MatterPacketInterference
public import LeanPool.C19FreeWaveLorentz.DiracPacketAmplitude
public import LeanPool.C19FreeWaveLorentz.DiracPacketFrame
public import LeanPool.C19FreeWaveLorentz.Obstructions
public import LeanPool.C19FreeWaveLorentz.RotationReadout
public import LeanPool.C19FreeWaveLorentz.DiracPacketWindow
public import LeanPool.C19FreeWaveLorentz.FixedBoostRefinement
public import LeanPool.C19FreeWaveLorentz.CommonClock
public import LeanPool.C19FreeWaveLorentz.VacuumFourierBasis
public import LeanPool.C19FreeWaveLorentz.MovingClock
public import LeanPool.C19FreeWaveLorentz.MaterialPickup
public import LeanPool.C19FreeWaveLorentz.Aperture
public import LeanPool.C19FreeWaveLorentz.MovingFringe
public import LeanPool.C19FreeWaveLorentz.TauCetiBridge
public import LeanPool.C19FreeWaveLorentz.ThomasWigner

/-!
# Quantitative Lorentz bounds for free waves on the C19 cubic lattice

Source: url:https://github.com/gpartin/LeanLorentzInvariance/tree/86fa67a4c0ce5b3149cb52ae6348fec9be9fb5eb
Authors: G. D. Partin
Status: verified
Main declarations: `LeanLorentz.free_wave_frame_refinement`,
  `LeanLorentz.centered_equal_wavelength_bound`, `LeanLorentz.construct_axially_boosted_free_chart`,
  `LeanLorentz.massive_wave_frame_refinement`, `LeanLorentz.massive_wave_interference_bound`,
  `LeanLorentz.dirac_axial_packet_interference_bound`,
  `LeanLorentz.centered_equal_wavelength_sharp`, `LeanLorentz.dirac_frame_packet_bound`,
  `LeanLorentz.face_diagonal_frame_direction`, `LeanLorentz.clock_fringe_motion_correction`,
  `LeanLorentz.aligned_material_receiver_residual`,
  `LeanLorentz.clock_normalized_axis_face_rotation`, `LeanLorentz.dirac_joint_packet_bound`,
  `LeanLorentz.dirac_packet_window_bound`, `LeanLorentz.fixed_boost_rest_dispersion_floor`,
  `LeanLorentz.fixed_calibrated_cell_cannot_shrink`, `LeanLorentz.rotation_pair_exists`,
  `LeanLorentz.rotation_pair_calibration`, `LeanLorentz.rotation_pair_fixed_wavelength`,
  `LeanLorentz.rotation_pair_joint_limit`, `LeanLorentz.MovingFringe.signed_record`,
  `LeanLorentz.TauCetiBridge.native_observed_shell_tauCeti`,
  `LeanLorentz.TauCetiBridge.native_packet_tauCeti_phase_bound`,
  `LeanLorentz.TauCetiBridge.native_nonzero_tauCeti_matter_boost`,
  `LeanLorentz.inherited_half_commutator_01`, `LeanLorentz.inherited_half_commutator_12`,
  `LeanLorentz.inherited_half_commutator_20`, `LeanLorentz.finite_boost_order_defect_01`,
  `LeanLorentz.finite_wigner_spinor_factorization`, `LeanLorentz.finite_resultant_boost_mass_shell`,
  `LeanLorentz.finite_wigner_angle_ratio`, `LeanLorentz.finite_wigner_rotor_eq_inherited_turn`,
  `LeanLorentz.finite_wigner_inherited_turn_factorization`
Tags: mathematical-physics, cubic-lattice, lorentz-invariance, wave-equations, dispersion
MSC: 81T25, 35L05, 65M06
-/
