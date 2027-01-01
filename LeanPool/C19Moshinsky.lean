/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.TauCetiBridge

/-!
# Diffraction in time from a cubic lattice

Source: url:https://github.com/gpartin/LeanMoshinskyDerivation/tree/021f80f4ee09cf002152bd35468110eed6839964
Authors: G. D. Partin
Status: verified
Main declarations: `Moshinsky.apertureProfile_eq_fresnelArc`,
  `Moshinsky.dampedAperture_tendsto_profile`, `Moshinsky.aperture_intensity_tendsto_quarter`,
  `Moshinsky.native_finite_shutter_fresnel`, `Moshinsky.native_shutter_quarter_intensity`,
  `Moshinsky.movingAperture_translation`, `Moshinsky.native_moving_shutter_uniform`,
  `Moshinsky.native_moving_front_quarter_uniform`, `Moshinsky.fresnelArc_eq_tauCeti`,
  `Moshinsky.apertureProfile_eq_tauCeti`, `Moshinsky.native_finite_shutter_tauCeti`,
  `Moshinsky.native_moving_shutter_tauCeti`, `Moshinsky.aperture_tauCeti_exists_positive_ne_zero`
Tags: mathematical-physics, quantum-dynamics, fourier-analysis
MSC: 81Q05, 39A14
-/

/-! ## Upstream MIT notice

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
