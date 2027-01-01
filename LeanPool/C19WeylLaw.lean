/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under MIT license as described in the original repository LICENSE.
Authors: G. D. Partin
-/

/-
Ported from gpartin/LeanWeylLawDerivation at commit 13063629696e6d0a0c5f9f018037ecb3d1456572.
The owner source is MIT-licensed; the original copyright and permission
notice remain applicable to this port.
-/

module

public import LeanPool.C19WeylLaw.OrderedWeyl
public import LeanPool.C19WeylLaw.LatticeEigenmode

/-!
# Ordered native spatial Weyl law from the canonical C19 action

At fixed off-spectrum stiffness threshold, the native finite Fourier count
eventually agrees with the continuum comparison count. Taking the spatial
radius large afterward gives the 3D ball coefficient `4*pi/3` for one scalar
Fourier character per integer label. The lattice refinement may depend on
the chosen radius. No observer-calibrated frequency or simultaneous
high-energy/refinement law is claimed.

Source: url:https://github.com/gpartin/LeanWeylLawDerivation/tree/13063629696e6d0a0c5f9f018037ecb3d1456572
Authors: G. D. Partin
Status: verified in owner repo; LeanPool review pending
Main declarations: `WeylC19.ordered_native_spatial_weyl`,
  `WeylC19.arbitrarily_large_off_spectrum_radius`
Tags: mathematical-physics, spectral-theory, continuum-limit, lattice
MSC: 35P20, 81Q20
-/
