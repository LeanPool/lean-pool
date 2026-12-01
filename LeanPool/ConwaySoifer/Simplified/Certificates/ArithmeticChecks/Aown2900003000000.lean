/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown290000300000

meta import Mathlib.Tactic.FinCases  -- shake: keep

/-! Verify pair witnesses and updates to mandatory point sets before replay. -/

/-
Adapted from https://github.com/AnanasClassic/conway-soifer-n3-lean
at b71b1d22b6f7ebb0f0173fc70a66075f44c86ce6 (public release: 11 September 2026).
The original MIT grant is retained below; the Lean Pool adaptation is released under Apache 2.0.

MIT License

Copyright (c) 2026 Vladislav Kuznetsov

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

public section

namespace ConwaySoifer.Simplified.Certificates.Aown290000300000

open ConwaySoifer.Certificates

theorem checkedPair0_1 :
    pairCheck (model0.B 1 ++ [step0.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_2 :
    pairCheck (model0.B 2 ++ [step0.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_6 :
    pairCheck (model0.B 6 ++ [step0.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_7 :
    pairCheck (model0.B 7 ++ [step0.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair0_8 :
    pairCheck (model0.B 8 ++ [step0.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_9 :
    pairCheck (model0.B 9 ++ [step0.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints0 (owner : Fin 10) :
    (model0.insert step0).B owner = model1.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair1_1 :
    pairCheck (model1.B 1 ++ [step1.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_2 :
    pairCheck (model1.B 2 ++ [step1.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_6 :
    pairCheck (model1.B 6 ++ [step1.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_7 :
    pairCheck (model1.B 7 ++ [step1.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair1_8 :
    pairCheck (model1.B 8 ++ [step1.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_9 :
    pairCheck (model1.B 9 ++ [step1.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints1 (owner : Fin 10) :
    (model1.insert step1).B owner = model2.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair2_1 :
    pairCheck (model2.B 1 ++ [step2.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_2 :
    pairCheck (model2.B 2 ++ [step2.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_3 :
    pairCheck (model2.B 3 ++ [step2.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_7 :
    pairCheck (model2.B 7 ++ [step2.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair2_8 :
    pairCheck (model2.B 8 ++ [step2.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_9 :
    pairCheck (model2.B 9 ++ [step2.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints2 (owner : Fin 10) :
    (model2.insert step2).B owner = model3.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair3_0 :
    pairCheck (model3.B 0 ++ [step3.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair3_1 :
    pairCheck (model3.B 1 ++ [step3.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_3 :
    pairCheck (model3.B 3 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_4 :
    pairCheck (model3.B 4 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_5 :
    pairCheck (model3.B 5 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_6 :
    pairCheck (model3.B 6 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_8 :
    pairCheck (model3.B 8 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_9 :
    pairCheck (model3.B 9 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints3 (owner : Fin 10) :
    (model3.insert step3).B owner = model4.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair4_3 :
    pairCheck (model4.B 3 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_4 :
    pairCheck (model4.B 4 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_5 :
    pairCheck (model4.B 5 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_6 :
    pairCheck (model4.B 6 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_8 :
    pairCheck (model4.B 8 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_9 :
    pairCheck (model4.B 9 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints4 (owner : Fin 10) :
    (model4.insert step4).B owner = model5.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair5_0 :
    pairCheck (model5.B 0 ++ [step5.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair5_2 :
    pairCheck (model5.B 2 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_3 :
    pairCheck (model5.B 3 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_4 :
    pairCheck (model5.B 4 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_5 :
    pairCheck (model5.B 5 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_7 :
    pairCheck (model5.B 7 ++ [step5.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair5_8 :
    pairCheck (model5.B 8 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_9 :
    pairCheck (model5.B 9 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints5 (owner : Fin 10) :
    (model5.insert step5).B owner = model6.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair6_0 :
    pairCheck (model6.B 0 ++ [step6.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair6_2 :
    pairCheck (model6.B 2 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_3 :
    pairCheck (model6.B 3 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_4 :
    pairCheck (model6.B 4 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_5 :
    pairCheck (model6.B 5 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_6 :
    pairCheck (model6.B 6 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_8 :
    pairCheck (model6.B 8 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_9 :
    pairCheck (model6.B 9 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints6 (owner : Fin 10) :
    (model6.insert step6).B owner = model7.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair7_0 :
    pairCheck (model7.B 0 ++ [step7.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair7_2 :
    pairCheck (model7.B 2 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_3 :
    pairCheck (model7.B 3 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_4 :
    pairCheck (model7.B 4 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_5 :
    pairCheck (model7.B 5 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_6 :
    pairCheck (model7.B 6 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_8 :
    pairCheck (model7.B 8 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_9 :
    pairCheck (model7.B 9 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints7 (owner : Fin 10) :
    (model7.insert step7).B owner = model8.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Aown290000300000
