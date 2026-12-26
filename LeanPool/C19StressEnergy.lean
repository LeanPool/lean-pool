/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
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
  `StressEnergy.c19_pair_finite_domain`, `StressEnergy.c19_energy_finite_domain`,
  `StressEnergy.c19_cone_has_bounded_path`
Tags: mathematical-physics, conservation-laws, lattice-field-theory
MSC: 37K05, 70H15
-/
