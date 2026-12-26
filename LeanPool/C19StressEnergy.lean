/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19StressEnergy.EnergyMoment
public import LeanPool.C19StressEnergy.CenteredBalance
public import LeanPool.C19StressEnergy.SpatialFlux

/-!
# Native C19 energy transport toward stress-energy

Source: url:https://github.com/gpartin/LeanStressEnergyDerivation/tree/5a394937268b2dc736ec39c28a693cf194156dc3
Authors: G. D. Partin
Status: verified
Main declarations: `StressEnergy.energyMoment_hasDerivAt`,
  `StressEnergy.centered_energy_moment_balance`, `StressEnergy.directedEnergyFlux_projection`
Tags: mathematical-physics, conservation-laws, lattice-field-theory
MSC: 37K05, 70H15
-/
