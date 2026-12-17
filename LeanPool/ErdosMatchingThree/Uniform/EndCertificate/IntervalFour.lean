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

import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.Checks.IntervalFour

/-! # End-potential certificate for one shift interval -/

@[expose] public section

namespace UniformEMC

private theorem leftRectangle1 :
    type_of% EndCertificateChecks.IntervalFour.leftRectangle1 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFour.leftRectangle1

private theorem leftChain :
    okC 1 12 18 532 231 (-925) 1070
      [(1, -2521, 1949)] 0 1 = true := by
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨leftRectangle1, Or.inl (by decide)⟩

private theorem rightRectangle1 :
    type_of% EndCertificateChecks.IntervalFour.rightRectangle1 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFour.rightRectangle1

private theorem rightRectangle2 :
    type_of% EndCertificateChecks.IntervalFour.rightRectangle2 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFour.rightRectangle2

private theorem rightRectangle3 :
    type_of% EndCertificateChecks.IntervalFour.rightRectangle3 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFour.rightRectangle3

private theorem rightRectangle4 :
    type_of% EndCertificateChecks.IntervalFour.rightRectangle4 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFour.rightRectangle4

private theorem rightRectangle5 :
    type_of% EndCertificateChecks.IntervalFour.rightRectangle5 := by
  as_aux_lemma => exact EndCertificateChecks.IntervalFour.rightRectangle5

private theorem rightChain :
    okC 0 12 18 532 231 (-925) 1070
      [(14, -707, 62), (30, -1758, 821), (36, -1698, 789), (42, -1058, 504),
      (48, -197, 176)] 10 48 = true := by
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨rightRectangle1, Or.inr
      ⟨rightRectangle2, Or.inr
      ⟨rightRectangle3, Or.inr
      ⟨rightRectangle4, Or.inr
      ⟨rightRectangle5, Or.inl (by decide)⟩⟩⟩⟩⟩

/-- `0.6 ≤ ρ ≤ 0.9` -/
theorem runB4 : okI 12 18 532 231 (-925) 1070 1 10 [(1, -2521, 1949)]
    [(14, -707, 62), (30, -1758, 821), (36, -1698, 789), (42, -1058, 504), (48, -197,
      176)] = true := by
  simp only [okI, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
    by decide⟩, leftChain⟩, rightChain⟩

end UniformEMC
