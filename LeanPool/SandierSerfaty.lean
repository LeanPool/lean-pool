/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.ConfigEnergyTriangularLattice
public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.DivTwoPiTriangularEnergyLeNeutralEnergy
public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.ExistsJelliumEnergyEqNeutralEnergy
public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.TriangularFieldSpec
public import LeanPool.SandierSerfaty.Statements.Sphere.Theorems.SphereLogEnergyAsymptotics
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.ExistsUniqueIsTorusPotential
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.MulTriangularEnergyLeTorusEnergy
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.TendstoTorusEnergy
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.TorusDomainSpec
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.TorusPotentialSpec
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.PaperTriangularFieldSpec
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.TendstoPunctureFunctional
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.TriangularEnergyLeWholeEnergy

/-!
# Triangular minimality for planar Coulomb renormalized energy

Source: arxiv:2407.21194, url:https://github.com/scottnarmstrong/TriangularMinimality/tree/cfb166a41ae363e0f6126ba360b6c499d4db78fa
Authors: Scott Armstrong, Sylvia Serfaty
Status: verified
Main declarations: `SandierSerfaty.triangularEnergy_le_wholeEnergy`,
  `SandierSerfaty.paperTriangularField_spec`, `SandierSerfaty.mul_triangularEnergy_le_torusEnergy`,
  `SandierSerfaty.div_two_pi_triangularEnergy_le_neutralEnergy`,
  `SandierSerfaty.sphereLogEnergy_asymptotics`
Tags: Coulomb-energy, jellium, crystallization, logarithmic-potential, certified-numerics
MSC: 82B05, 52C15, 31A05, 35Q56
-/

/-!
This development formalizes the planar Coulomb energy lower bound and the associated jellium and
spherical logarithmic energy results. It retains the periodic potential, screening argument, and
kernel-checked interval certificate used in the square-torus estimate.

The source includes contributions by Scott Armstrong and Sylvia Serfaty. The two
arithmetic modules credit Zohar Komargodski. The Lean proofs were written by AI agents
under the upstream authors' supervision.
-/
