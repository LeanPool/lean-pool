/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from gpartin/LeanBogoliubovDerivation. The original notice follows.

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

public import LeanPool.C19Bogoliubov.Bogoliubov

/-!
# Live density modes and Bogoliubov dispersion on a cubic lattice

Source: url:https://github.com/gpartin/LeanBogoliubovDerivation/tree/4c2e176f9f5b3abbddf19385f974ada5744729bd
Authors: G. D. Partin
Status: verified
Main declarations: `C19Bogoliubov.two_matter_sound_speeds`, `C19Bogoliubov.critical_density_unique`,
  `C19Bogoliubov.bogoliubov_coefficients_positive`, `C19Bogoliubov.bogoliubov_live_limit`
Tags: mathematical-physics, continuum-limit, difference-equations, spectral-theory
MSC: 37M05, 39A30, 35Q55
-/
