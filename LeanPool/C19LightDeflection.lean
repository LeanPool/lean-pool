/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.CarrierEnergy
public import LeanPool.C19LightDeflection.FlightReturn
public import LeanPool.C19LightDeflection.GlobalImpulse

/-
Upstream license for the imported material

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

/-!
# Finite-time transverse energy transport in a nonlinear C19 lattice

Source: url:https://github.com/gpartin/LeanLensingDerivation/tree/6081d477354a97e768dcfc0b87b9c3df13c734ec
Authors: G. D. Partin
Status: verified
Main declarations: `LightDeflection.Dynamic.behindTip`, `LightDeflection.Dynamic.allSitesTest`,
  `LightDeflection.Dynamic.noUniversalLimit`, `LightDeflection.Dynamic.cannotReverseAlone`,
  `LightDeflection.Dynamic.weakPassage`, `LightDeflection.Dynamic.Flyby.complete`,
  `LightDeflection.Dynamic.Flyby.Carrier.balance`,
  `LightDeflection.Dynamic.Flyby.GlobalImpulse.noSpringImpulse`,
  `LightDeflection.Dynamic.Flyby.GlobalImpulse.transferLaw`,
  `LightDeflection.Dynamic.Flyby.GlobalImpulse.globalImpulse`
Tags: mathematical-physics, lattice-dynamics, energy-transport, waves
MSC: 39A14, 78A25
-/
