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

import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.Checks.IntervalFive

/-! # End-potential certificate for one shift interval -/

@[expose] public section

namespace UniformEMC

private theorem leftRectangle1 :
    okB 1 18 24 522 (-1152) 1911 (-395) 0 2 (-1055) 368 = true := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFive.leftRectangle1

private theorem leftChain :
    okC 1 18 24 522 (-1152) 1911 (-395)
      [(2, -1055, 368)] 0 2 = true := by
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨leftRectangle1, Or.inl (by decide)⟩

private theorem rightRectangle1 :
    okB 0 18 24 522 (-1152) 1911 (-395) 16 24 (-1314) 551 = true := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFive.rightRectangle1

private theorem rightRectangle2 :
    okB 0 18 24 522 (-1152) 1911 (-395) 24 32 (-1773) 829 = true := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFive.rightRectangle2

private theorem rightRectangle3 :
    okB 0 18 24 522 (-1152) 1911 (-395) 32 40 (-1452) 668 = true := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFive.rightRectangle3

private theorem rightRectangle4 :
    okB 0 18 24 522 (-1152) 1911 (-395) 40 48 (-349) 227 = true := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFive.rightRectangle4

private theorem rightChain :
    okC 0 18 24 522 (-1152) 1911 (-395)
      [(24, -1314, 551), (32, -1773, 829), (40, -1452, 668), (48, -349, 227)] 16 48 = true := by
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨rightRectangle1, Or.inr
      ⟨rightRectangle2, Or.inr
      ⟨rightRectangle3, Or.inr
      ⟨rightRectangle4, Or.inl (by decide)⟩⟩⟩⟩

/-- `0.9 ≤ ρ ≤ 1.2` -/
theorem runB5 : okI 18 24 522 (-1152) 1911 (-395) 2 16 [(2, -1055, 368)]
    [(24, -1314, 551), (32, -1773, 829), (40, -1452, 668), (48, -349, 227)] = true := by
  simp only [okI, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
    by decide⟩, leftChain⟩, rightChain⟩

end UniformEMC
