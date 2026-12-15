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

/-! # End-potential derivative and line bounds -/

@[expose] public section

namespace UniformEMC

open MatchingCertificate


/-- `1830 (G_h(t) - 2/3) + 400 - 1000 t ≥ 0` on `[-2, -1/2]` and on `[-1/2, 1]`. -/
theorem runR : (chkT 1830 (-3000000000000) (3000000000 * (2400 - 1220)) 0 (sg 2 es eTop 0 3) (sg 2
    xs10 0 0 3) (powT 2 2 2 10) (powT 2 2 2 10) &&
    chkT 1830 (-3000000000000) (3000000000 * (2400 - 1220)) 0 (sg 2 es eTop 3 6) (sg 2 xs10 0 3 6)
      (powT 2 2 2 10) (powT 2 2 2 10)) = true := by
  decide +kernel

/-- The coefficients of `x⁹, …, x⁰` in the density `3·10⁹ G_h'`. -/
def ds : List ℤ := [125749120, -1743032502, 9766552720, -28147891933, 44069289588, -37001651665,
    16198281320, -3123332283, 174757616, 19229857]

/-- `G_h' ≥ 1/400` on `[-2, -13/8]` and on `[-13/8, 1]`. -/
theorem runGh : (chk2 1 (-7500000) (comp 0 3 3 (qpows 8 8 8 ds [[1]]) [[0]]) (powT 8 8 8 10) &&
    chk2 1 (-7500000) (comp 3 24 24 (qpows 8 8 8 ds [[1]]) [[0]]) (powT 8 8 8 10)) = true
      := by decide +kernel

end UniformEMC
