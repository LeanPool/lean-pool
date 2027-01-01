/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Memory
public import LeanPool.C19Born.Trials
public import LeanPool.C19Born.TauCetiComparison
public import LeanPool.C19Born.MathlibProjectionComparison
public import LeanPool.C19Born.AxQMComparison

/-!
# Exact spin fractions from discrete charge and face intensities

Source: url:https://github.com/gpartin/LeanBornRuleDerivation/tree/138a68399669ef53b4cddafb681d03114f873922
Authors: G. D. Partin
Status: verified
Main declarations: `C19Born.Angles.unique_split`, `C19Born.Angles.weights_from_action`,
  `C19Born.Live.all_steps`, `C19Born.Optics.combined`, `C19Born.Memory.symmetry_iff`,
  `C19Born.Memory.two_contacts`, `C19Born.Memory.equal_weights_no_wins`,
  `C19Born.TauCetiComparison.native_charge_to_ray`,
  `C19Born.TauCetiComparison.complete_probability_mass`,
  `C19Born.TauCetiComparison.native_charge_range`,
  `C19Born.TauCetiComparison.native_charge_zero_iff`,
  `C19Born.TauCetiComparison.native_charge_one_iff`,
  `C19Born.TauCetiComparison.unequal_native_ray_weights`,
  `C19Born.TauCetiComparison.native_ray_angle`,
  `C19Born.TauCetiComparison.native_charge_to_reference_ray`,
  `C19Born.TauCetiComparison.complex_reference_witness`,
  `C19Born.MathlibProjectionComparison.positive_filter_eq`,
  `C19Born.MathlibProjectionComparison.negative_filter_eq`,
  `C19Born.MathlibProjectionComparison.independent_projection_pair`,
  `C19Born.MathlibProjectionComparison.independent_norm_partition`,
  `C19Born.MathlibProjectionComparison.native_charge_to_projector_norms`,
  `C19Born.MathlibProjectionComparison.independent_projector_ray_probabilities`,
  `C19Born.MathlibProjectionComparison.coordinate_native_outcomes`,
  `C19Born.AxQMComparison.native_measurement_projective`,
  `C19Born.AxQMComparison.positive_measurement_filter`,
  `C19Born.AxQMComparison.negative_measurement_filter`,
  `C19Born.AxQMComparison.native_charge_to_measurement`,
  `C19Born.AxQMComparison.independent_unequal_measurement_witness`
Tags: mathematical-physics, polarization, spin
MSC: 81P15, 81R05
-/

/-
Upstream MIT notice for the Born and Pauli sources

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
