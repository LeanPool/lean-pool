/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from gpartin/LeanKortewegDeVriesDerivation. The original notice follows.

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

public import LeanPool.C19KortewegDeVries.PacketProjection
public import LeanPool.C19KortewegDeVries.PacketTangentEnergy
public import LeanPool.C19KortewegDeVries.ModalProjection
public import LeanPool.C19KortewegDeVries.TauCetiLinearizedLax

/-!
# Slow acoustic steepening and centered energy on an occupied C19 lattice

Source: url:https://github.com/gpartin/LeanKortewegDeVriesDerivation/tree/5b42ea3a9e1daedccbb44375c7a79a561541055f
Authors: G. D. Partin
Status: verified
Main declarations: `C19KdV.Packet.native_projected_steepening`,
  `C19KdV.Packet.native_slow_steepening_nonzero`, `C19KdV.Packet.axis_tangent_energy_coercive`,
  `C19KdV.native_cubic_time_matches_linearized_lax`, `C19KdV.native_slow_linearized_lax_witness`
Tags: mathematical-physics, continuum-limit, difference-equations, spectral-theory
MSC: 37M05, 39A30, 35Q55
-/
