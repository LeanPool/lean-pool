/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Wigner.PacketGrid
public import LeanPool.C19Wigner.Negativity
public import LeanPool.C19Wigner.Overlap
public import LeanPool.C19Wigner.Controls
public import LeanPool.C19Wigner.EhrenfestBridge
public import LeanPool.C19Wigner.HudsonComparison

/-!
# Wigner transport and interference on a cubic lattice

Source: url:https://github.com/gpartin/LeanWignerDerivation/tree/85913c3715a2ef8f3e4dcc72bae81f32d5b13ca2
Authors: G. D. Partin
Status: verified
Main declarations: `C19Wigner.wigner_closed_native_tick`,
  `C19Wigner.native_wigner_packet_converges`, `C19Wigner.native_wigner_sampled_shear`,
  `C19Wigner.phaseSpaceInner_wigner_spatial`, `C19Wigner.phaseSpace_reversal`,
  `C19Wigner.native_wigner_overlap_conserved`, `C19Wigner.native_two_mode_negativity`,
  `C19Wigner.native_wigner_eq_hudson`, `C19Wigner.native_wigner_nonneg_iff_stabilizer`,
  `C19Wigner.period_three_nonstabilizer`
Tags: mathematical-physics, quantum-dynamics, fourier-analysis
MSC: 81Q05, 39A14
-/
