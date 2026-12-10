/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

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

public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate

/-! # Boundary and lattice certificate checks -/

@[expose] public section

namespace UniformEMC

open MatchingCertificate


theorem runE3 : allLT okE3 24 = true := by decide +kernel

theorem runE0 : allLT okE0 24 = true := by decide +kernel

/-- The sums at the lattice points with `i + j + k = 48`, and the sizes of the entries of `tX`. -/
theorem runLat : allLT (fun i => Nat.ble (nthN tX i) 786432 && allLT (fun j =>
    bif Nat.ble 24 (i + j) then
    Nat.ble (nthN tX i + nthN tX j + nthN tX (48 - i - j)) 1572864 &&
    Nat.ble (nthN tZ i + nthN tZ j + nthN tZ (48 - i - j)) 524288 else true) 25) 25 = true
      := by decide +kernel

end UniformEMC
