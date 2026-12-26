/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Ehrenfest.OccupiedMotion
public import LeanPool.C19Ehrenfest.Statements

/-!
# Free-packet Ehrenfest dynamics on the C19 lattice

Source: url:https://github.com/gpartin/LeanEhrenfestDerivation/tree/8b64ef6d1ae76ebd04482969c3f6ae8ee760d26b
Authors: G. D. Partin
Status: verified
Main declarations: `EhrenfestChallenge.lattice_motion`,
  `EhrenfestChallenge.lattice_momentum_conserved`, `EhrenfestChallenge.continuum_displacement_bound`
Tags: mathematical-physics, lattice-waves, fourier-analysis
MSC: 81Q05, 39A14
-/
