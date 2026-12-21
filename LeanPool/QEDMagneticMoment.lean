/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.QEDMagneticMoment.Frozen.Graded.LszFiveLeptonPauliLimit
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.A2FourMemMuon
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.A2FourMemTau
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.A2FourPasEqA2Four
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.TendstoA2FourOne
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.VertexOrderFiveLeptonPauliLimit
public import LeanPool.QEDMagneticMoment.Frozen.OneLoop.OneLoopAnomalyCodata2022
public import LeanPool.QEDMagneticMoment.Frozen.TwoLoop.A1FourBounds
public import LeanPool.QEDMagneticMoment.Frozen.TwoLoop.A1FourBoundsFine
public import LeanPool.QEDMagneticMoment.Frozen.TwoLoop.JointEnergyFirstIntegrableVertexOrderFive
public import LeanPool.QEDMagneticMoment.Frozen.TwoLoop.VertexOrderFivePauliLimit
public import LeanPool.QEDMagneticMoment.Frozen.WickModel.LszAmplitudePauliLandeFactorLimit
public import LeanPool.QEDMagneticMoment.Frozen.WickModel.LszFormFactorExistsUnique
public import LeanPool.QEDMagneticMoment.Frozen.WickModel.LszSourceMagneticMomentLimit
public import LeanPool.QEDMagneticMoment.TwoLoop.PauliVillarsRegulators

/-!
# One- and two-loop electron magnetic moment in perturbative QED

Source: url:https://github.com/scottnarmstrong/QED-dev/blob/9a2ed7bcba779a9e8e3167b6f3a1da47db9c31e7/docs/campaign/DECISIONS.md
Authors: Scott Armstrong
Status: verified
Main declarations: `QED.WickModel.lszAmplitude_pauli_landeFactor_limit`,
  `QED.TwoLoop.isFormFactorPair_vertexOrderFive_pauli_limit`,
  `QED.TwoLoop.jointEnergyFirstIntegrable_vertexOrderFive`,
  `QED.Lepton.isFormFactorPair_vertexOrderFive_lepton_pauli_limit`,
  `QED.Graded.isSpinFormFactorPair_lszFive_lepton_pauli_limit`
Tags: quantum-electrodynamics, perturbation-theory, magnetic-moment, certified-numerics
MSC: 81V10, 81T18, 81T15
-/

/-!
The one- and two-loop electron magnetic-moment calculations in perturbative QED.
The development uses on-shell renormalization and Pauli–Villars regulators.
-/
