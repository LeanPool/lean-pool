/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19QuantumRecurrence.Quantitative
public import LeanPool.C19QuantumRecurrence.SampledPacket
public import LeanPool.C19QuantumRecurrence.Witness
public import LeanPool.C19QuantumRecurrence.TauCetiRecurrence

/-!
# Quantum recurrence and dephasing on a cubic lattice

Source: url:https://github.com/gpartin/LeanQuantumRecurrenceDerivation/tree/7694e1138e22cc9a1cb4679e0617f6d92a237369
Authors: G. D. Partin
Status: verified
Main declarations: `C19Recurrence.periodic_quantitative_revival`,
  `C19Recurrence.orthogonal_four_revives_eight`, `C19Recurrence.infinite_overlap_dephases`,
  `C19Recurrence.sampled_overlap_tendsto`, `C19Recurrence.sampled_revival_escapes`,
  `C19Recurrence.packet_return_readout`, `C19Recurrence.tau_uniform_native_return`,
  `C19Recurrence.tau_edge_return_witness`
Tags: mathematical-physics, quantum-dynamics, fourier-analysis
MSC: 81Q05, 39A14
-/
