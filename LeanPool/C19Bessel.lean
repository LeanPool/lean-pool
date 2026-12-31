/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.ForwardRing
public import LeanPool.C19Bessel.J0Local
public import LeanPool.C19Bessel.NarrowRing
public import LeanPool.C19Bessel.AngularMismatch
public import LeanPool.C19Bessel.J0Angular
public import LeanPool.C19Bessel.SineChartIntegral
public import LeanPool.C19Bessel.BesselRadialBound
public import LeanPool.C19Bessel.PreparedRingChart
public import LeanPool.C19Bessel.IdealPolar
public import LeanPool.C19Bessel.ChartFactorization
public import LeanPool.C19Bessel.PreparedIntegralFactor
public import LeanPool.C19Bessel.TransversePlane
public import LeanPool.C19Bessel.TransverseSupport
public import LeanPool.C19Bessel.TransverseRadial
public import LeanPool.C19Bessel.RadialAnnulus
public import LeanPool.C19Bessel.TransverseFubini
public import LeanPool.C19Bessel.AngleScaling
public import LeanPool.C19Bessel.SineWeightFacts
public import LeanPool.C19Bessel.SineProduct
public import LeanPool.C19Bessel.IdealSinePolar
public import LeanPool.C19Bessel.AngularDirection
public import LeanPool.C19Bessel.PolarProfile
public import LeanPool.C19Bessel.RadialProfile
public import LeanPool.C19Bessel.PreparedJ0Profile

/-!
# Finite-width Bessel profile from a cubic-lattice wave packet

Source: url:https://github.com/gpartin/LeanBesselDerivation/tree/a77e4f92eca3e7e9e5972b2df236b1b31beca8f3
Authors: G. D. Partin
Status: verified
Main declarations: `C19Bessel.prepared_native_ring_J0_profile`, `C19Bessel.prepared_radial_mass_pos`
Tags: mathematical-physics, quantum-dynamics, bessel-functions
MSC: 81Q05, 33C10
-/


/-! # Finite-width Bessel profile from a cubic-lattice wave packet

Source: url:https://github.com/gpartin/LeanBesselDerivation/tree/a77e4f92eca3e7e9e5972b2df236b1b31beca8f3
Authors: G. D. Partin
Main results: `C19Bessel.prepared_native_ring_J0_profile`, `C19Bessel.prepared_radial_mass_pos`.

## Upstream MIT license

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

## Adapted angular proof attribution

# Third-party notices

`LeanBesselDerivation/J0Angular.lean` adapts the proof architecture and substantial Lean source of `ProjectKoios/BandGauge/SpecialFunctions/BesselJZeroIntegral.lean` from [eragasa/projectkoios-formal at 207ec22](https://github.com/eragasa/projectkoios-formal/blob/207ec22c82b8d550a66fc272617f1487dc418bf3/ProjectKoios/BandGauge/SpecialFunctions/BesselJZeroIntegral.lean), copyright 2026 Eugene Joseph M. Ragasa, Apache License 2.0. The source file credits naok1's `QuantumTheory.Transport.polarFourierZerothAngularKernel_eq_besselJ` in [LeanCondensedMatter](https://github.com/naoki-cpp/LeanCondensedMatter/blob/47d64b9d2e85522dbbef295bf0ce3d2a1d0afe87/LeanCondensedMatter/Transport/Analysis/PolarFourier.lean). The adaptation changes the namespace and repository imports; the mathematical theorem and argument remain attributed to those authors. See `LICENSE-APACHE-2.0` for the license text. The repository's other original files remain under `LICENSE` (MIT).
-/
