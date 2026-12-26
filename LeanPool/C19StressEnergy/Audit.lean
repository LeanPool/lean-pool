/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Downstream port of gpartin/LeanStressEnergyDerivation at 5a394937268b2dc736ec39c28a693cf194156dc3.
The MIT source notice is retained in this repository.
-/
module

public import LeanPool.C19StressEnergy.SpatialFlux

#check StressEnergy.energyMoment_hasDerivAt
#check StressEnergy.centered_energy_moment_balance
#check StressEnergy.directedEnergyFlux_projection
#check StressEnergy.parallel_flux_unique
#check StressEnergy.spatial_energy_moment_hasDerivAt

#print axioms StressEnergy.energyMoment_hasDerivAt
#print axioms StressEnergy.centered_energy_moment_balance
#print axioms StressEnergy.directedEnergyFlux_projection
#print axioms StressEnergy.parallel_flux_unique
