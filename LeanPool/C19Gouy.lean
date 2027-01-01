/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Witness
public import LeanPool.C19Gouy.TauCetiBridge

/-!
# Gouy phase of a freely diffracting Gaussian wave packet

Source: url:https://github.com/gpartin/LeanGouyDerivation/tree/c3575d0d4851de013b227e7c23e6bcc2e58c912f
Authors: G. D. Partin
Status: verified
Main declarations: `Gouy.native_gouy_limit`, `Gouy.certified_window_angle`,
  `Gouy.explicit_one_axis_tick`, `Gouy.explicit_two_axis_tick`,
  `Gouy.tauGaussianRepresentative_existsUnique`, `Gouy.native_gouy_to_tauceti_center`,
  `Gouy.native_gouy_to_tauceti_angle`, `Gouy.native_tauceti_one_spreading_witness`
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
