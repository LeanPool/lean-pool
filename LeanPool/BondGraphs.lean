/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.BondGraphs.Dirac
public import LeanPool.BondGraphs.Junctions
public import LeanPool.BondGraphs.Energy
public import LeanPool.BondGraphs.Examples

/-!
# Bond graphs, Dirac structures and energy balance

Source: doi:10.1561/2600000002
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.BondGraphs.IsDirac.power_eq_zero`,
  `LeanPool.BondGraphs.isDirac_iff_power_eq_zero_and_finrank`,
  `LeanPool.BondGraphs.isDirac_prod_iff`, `LeanPool.BondGraphs.isDirac_flowGraph_iff`,
  `LeanPool.BondGraphs.isDirac_zeroJunction`, `LeanPool.BondGraphs.isDirac_kirchhoffNetwork`,
  `LeanPool.BondGraphs.energy_balance`, `LeanPool.BondGraphs.dcMotor_energy_balance`
Tags: bond-graphs, dirac-structures, port-hamiltonian-systems, energy-balance, electrical-networks
MSC: 94C05, 93C05, 53D17
-/

/-!
## Overview

A bond graph describes a physical system as elements (storage, resistive, sources) exchanging
power through bonds, each carrying a flow and an effort whose product is the power, and joined by
a junction structure of `0`-junctions, `1`-junctions, transformers and gyrators. The junction
elements below are Dirac structures, with gyrators modeled by skew-adjoint effort-from-flow
maps. Power conservation for a Dirac structure gives the energy balance at a time when each
storage element's energy derivative equals the power entering its bond.

* `LeanPool.BondGraphs.Dirac`: Dirac structures on flows and efforts, power conservation, the
  dimension characterisation, Kirchhoff-type structures `K × Kᗮ`, and graphs of skew-adjoint
  maps;
* `LeanPool.BondGraphs.Junctions`: `0`- and `1`-junctions, transformers and gyrators, Kirchhoff
  networks of a linear map and Tellegen's theorem;
* `LeanPool.BondGraphs.Energy`: the energy balance of a bond graph with storage, resistive and
  source elements, a differential dissipation inequality, conservation and monotonicity;
* `LeanPool.BondGraphs.Examples`: the series RLC circuit and the DC motor.

References: A. van der Schaft, D. Jeltsema, *Port-Hamiltonian Systems Theory: An Introductory
Overview*, Foundations and Trends in Systems and Control 1 (2014), 173–378; T. Courant, *Dirac
manifolds*, Trans. Amer. Math. Soc. 319 (1990), 631–661; B. Coya, *Circuits, Bond Graphs, and
Signal-Flow Diagrams: A Categorical Perspective*, arXiv:1805.08290 (2018).
-/
