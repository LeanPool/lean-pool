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

public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.Programs

/-! # Rectangle coefficient checks for one shift interval

These computations use the certificate programs directly, so Lake can build them in
parallel with the uniform matching certificate. -/

public section

namespace UniformEMC.EndCertificateChecks.IntervalOne

theorem leftRectangle1 :
    okB 1 2 4 487 0 0 0 0 4 (-667) 0 = true := by
  decide +kernel

theorem rightRectangle1 :
    okB 0 2 4 487 0 0 0 5 17 (-667) 0 = true := by
  decide +kernel

theorem rightRectangle2 :
    okB 0 2 4 487 0 0 0 17 33 (-667) 0 = true := by
  decide +kernel

theorem rightRectangle3 :
    okB 0 2 4 487 0 0 0 33 45 (-667) 0 = true := by
  decide +kernel

theorem rightRectangle4 :
    okB 0 2 4 487 0 0 0 45 48 (-667) 0 = true := by
  decide +kernel

end UniformEMC.EndCertificateChecks.IntervalOne
