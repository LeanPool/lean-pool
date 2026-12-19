/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Ported from gpartin/LeanDarkEnergyDerivation at commit
af82ee47ec9f202b9628c8d51abd2cb74ddcc3f0. The upstream notice follows.

MIT License

Copyright (c) 2026 Greg D. Partin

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

public import LeanPool.C19Pulse.Comparison
public import LeanPool.C19Pulse.PulsePickup
public import LeanPool.C19Pulse.PulseForward
public import LeanPool.C19Pulse.Receiver

/-!
# Ordered phase shifts and opposite rate comparisons in a cubic lattice

Source: url:https://github.com/gpartin/LeanDarkEnergyDerivation/blob/5784648612342c54cf701dff215f066fd07ae6b1/README.md
Authors: G. D. Partin
Status: verified
Main declarations: `C19Pulse.Station.CircularSector.Pulse.VersionOne.observedFamily`,
  `C19Pulse.Station.CircularSector.Pulse.VersionOne.fixedExample`,
  `C19Pulse.Station.CircularSector.Pulse.VersionOne.control`,
  `C19Pulse.Station.CircularSector.Pulse.VersionOne.selectedFit`,
  `C19Pulse.Station.CircularSector.Pulse.Forward.sameSharesOppositeRates`,
  `C19Pulse.Station.FacePickup.noDecoder`,
  `C19Pulse.Station.FacePickup.Receiver.material_measurement`
Tags: mathematical-physics, lattice, difference-equations
MSC: 39A12, 65M06
-/
