/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from gpartin/LeanGrossPitaevskiiDerivation. The original notice follows.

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

public import LeanPool.C19GrossPitaevskii.Comparison
public import LeanPool.C19GrossPitaevskii.GradientEnergy
public import LeanPool.C19GrossPitaevskii.ModeLimit
public import LeanPool.C19GrossPitaevskii.ThresholdCurvature

/-!
# Density-dependent frequency and the scalar Gross–Pitaevskii obstruction

Source: url:https://github.com/gpartin/LeanGrossPitaevskiiDerivation/tree/33524ff89b73a29a612d34523403aa634bd8b79f
Authors: G. D. Partin
Status: verified
Main declarations: `C19GrossPitaevskii.density_frequency_derivative`,
  `C19GrossPitaevskii.density_frequency_curvature`, `C19GrossPitaevskii.sound_matches`,
  `C19GrossPitaevskii.live_grid_eventually_above_cubic`,
  `C19GrossPitaevskii.two_gradient_recovers_native`
Tags: mathematical-physics, continuum-limit, difference-equations, spectral-theory
MSC: 37M05, 39A30, 35Q55
-/
