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

import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.Checks.IntervalOne

/-! # End-potential certificate for one shift interval -/

@[expose] public section

namespace UniformEMC

private theorem leftRectangle1 :
    type_of% EndCertificateChecks.IntervalOne.leftRectangle1 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalOne.leftRectangle1

private theorem leftChain :
    okC 1 2 4 487 0 0 0
      [(4, -667, 0)] 0 4 = true := by
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨leftRectangle1, Or.inl (by decide)⟩

private theorem rightRectangle1 :
    type_of% EndCertificateChecks.IntervalOne.rightRectangle1 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalOne.rightRectangle1

private theorem rightRectangle2 :
    type_of% EndCertificateChecks.IntervalOne.rightRectangle2 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalOne.rightRectangle2

private theorem rightRectangle3 :
    type_of% EndCertificateChecks.IntervalOne.rightRectangle3 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalOne.rightRectangle3

private theorem rightRectangle4 :
    type_of% EndCertificateChecks.IntervalOne.rightRectangle4 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalOne.rightRectangle4

private theorem rightChain :
    okC 0 2 4 487 0 0 0
      [(17, -667, 0), (33, -667, 0), (45, -667, 0), (48, -667, 0)] 5 48 = true := by
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨rightRectangle1, Or.inr
      ⟨rightRectangle2, Or.inr
      ⟨rightRectangle3, Or.inr
      ⟨rightRectangle4, Or.inl (by decide)⟩⟩⟩⟩

/-- `0.1 ≤ ρ ≤ 0.2` -/
theorem runB1 : okI 2 4 487 0 0 0 4 5 [(4, -667, 0)]
    [(17, -667, 0), (33, -667, 0), (45, -667, 0), (48, -667, 0)] = true := by
  simp only [okI, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
    by decide⟩, leftChain⟩, rightChain⟩

end UniformEMC
