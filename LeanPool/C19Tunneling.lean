/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/

/-
MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.C19Tunneling.OutgoingLead
public import LeanPool.C19Tunneling.Scattering
public import LeanPool.C19Tunneling.Hyperbolic
public import LeanPool.C19Tunneling.IndependentStrip

/-!
# Finite lattice transmission and a static barrier obstruction

Source: url:https://github.com/gpartin/LeanTunnelingDerivation/tree/f4425ea289a7f7da5fcffb7d2e9f9586c9a7c826
Authors: G. D. Partin
Status: verified
Main declarations: `Tunneling.transmission_pow_bounds`, `Tunneling.row_transmission_bound`,
  `Tunneling.sharp_lead_obstruction`, `Tunneling.IndependentStrip.transmission_chebyshev`,
  `Tunneling.IndependentStrip.native_current_hyperbolic_from_chebyshev`,
  `Tunneling.IndependentStrip.depth_jacobi_basis`,
  `Tunneling.IndependentStrip.depth_jacobi_boundary`,
  `Tunneling.IndependentStrip.native_jacobi_green`,
  `Tunneling.IndependentStrip.native_current_from_jacobi`,
  `Tunneling.IndependentStrip.imported_pair_wronskian`,
  `Tunneling.IndependentStrip.imported_strip_witness`
Tags: mathematical-physics, scattering, lattice-field-theory
MSC: 81U05, 39A21
-/
