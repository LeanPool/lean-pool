/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.OutgoingLead
public import LeanPool.C19Tunneling.Scattering
public import LeanPool.C19Tunneling.Hyperbolic

/-!
# Finite lattice transmission and a static barrier obstruction

Source: url:https://github.com/gpartin/LeanTunnelingDerivation/tree/f4425ea289a7f7da5fcffb7d2e9f9586c9a7c826
Authors: G. D. Partin
Status: verified
Main declarations: `Tunneling.transmission_pow_bounds`, `Tunneling.row_transmission_bound`,
  `Tunneling.sharp_lead_obstruction`
Tags: mathematical-physics, scattering, lattice-field-theory
MSC: 81U05, 39A21
-/
