/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Original MIT source notice retained for the adapted proof files:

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

public import LeanPool.C19StressEnergy.EnergyMoment
public import LeanPool.C19StressEnergy.CenteredBalance
public import LeanPool.C19StressEnergy.SpatialFlux
public import LeanPool.C19StressEnergy.Locality
public import LeanPool.C19StressEnergy.CausalCone
public import LeanPool.C19StressEnergy.EnergyCausality
public import LeanPool.C19StressEnergy.C19Cone
public import LeanPool.C19StressEnergy.C19Speed
public import LeanPool.C19StressEnergy.C19Path

/-!
# Native C19 energy transport and finite causal cones

Source: url:https://github.com/gpartin/LeanStressEnergyDerivation/tree/fafdcd9bffcc3a0e0457168619d78bc5fb8c193c
Authors: G. D. Partin
Status: verified
Main declarations: `StressEnergy.energyMoment_hasDerivAt`,
  `StressEnergy.centered_energy_moment_balance`, `StressEnergy.directedEnergyFlux_projection`,
  `StressEnergy.parallel_flux_unique`, `StressEnergy.c19_pair_finite_domain`,
  `StressEnergy.c19_energy_finite_domain`, `StressEnergy.c19_cone_has_bounded_path`
Tags: mathematical-physics, conservation-laws, lattice-field-theory
MSC: 37K05, 70H15
-/
