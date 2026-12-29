/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanJeansDerivation. The original notice follows.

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

public import LeanPool.C19JeansInstability.Witness
public import LeanPool.C19JeansInstability.ResolvedLimit

/-!
# Density instability and the cold-wave Jeans cutoff on a cubic lattice

Source: url:https://github.com/gpartin/LeanJeansDerivation/tree/2e951cf3c679f26bfd233023913093be4ff5c7f7
Authors: G. D. Partin
Status: verified
Main declarations: `C19Jeans.native_jeans_pair`, `C19Jeans.unstable_below_unique_cutoff`,
  `C19Jeans.resolved_occupied_roots_close`, `C19Jeans.standard_wave_form`
Tags: mathematical-physics, continuum-limit, difference-equations, spectral-theory
MSC: 37M05, 39A30, 35Q55
-/
