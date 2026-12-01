/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint170000180000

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

namespace ConwaySoifer.Simplified.Certificates.Sint170000180000

open ConwaySoifer.Certificates

theorem checkedPair8_0 :
    pairCheck (model8.B 0 ++ [step8.q]) 9000000000000 4 5 0 1 100 12 = true := by
  rfl

theorem checkedPair8_1 :
    pairCheck (model8.B 1 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_2 :
    pairCheck (model8.B 2 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_3 :
    pairCheck (model8.B 3 ++ [step8.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_5 :
    pairCheck (model8.B 5 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_6 :
    pairCheck (model8.B 6 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_7 :
    pairCheck (model8.B 7 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_9 :
    pairCheck (model8.B 9 ++ [step8.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints8 (owner : Fin 10) :
    (model8.insert step8).B owner = model9.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair9_0 :
    pairCheck (model9.B 0 ++ [step9.q]) 9000000000000 4 5 0 1 100 12 = true := by
  rfl

theorem checkedPair9_1 :
    pairCheck (model9.B 1 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_2 :
    pairCheck (model9.B 2 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_3 :
    pairCheck (model9.B 3 ++ [step9.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_5 :
    pairCheck (model9.B 5 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_6 :
    pairCheck (model9.B 6 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_7 :
    pairCheck (model9.B 7 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_9 :
    pairCheck (model9.B 9 ++ [step9.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints9 (owner : Fin 10) :
    (model9.insert step9).B owner = model10.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair10_0 :
    pairCheck (model10.B 0 ++ [step10.q]) 9000000000000 4 5 0 1 100 12 = true := by
  rfl

theorem checkedPair10_1 :
    pairCheck (model10.B 1 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_2 :
    pairCheck (model10.B 2 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_3 :
    pairCheck (model10.B 3 ++ [step10.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_5 :
    pairCheck (model10.B 5 ++ [step10.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_6 :
    pairCheck (model10.B 6 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_7 :
    pairCheck (model10.B 7 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_8 :
    pairCheck (model10.B 8 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_9 :
    pairCheck (model10.B 9 ++ [step10.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints10 (owner : Fin 10) :
    (model10.insert step10).B owner = model11.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair11_0 :
    pairCheck (model11.B 0 ++ [step11.q]) 9000000000000 4 5 0 1 100 12 = true := by
  rfl

theorem checkedPair11_1 :
    pairCheck (model11.B 1 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_2 :
    pairCheck (model11.B 2 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_3 :
    pairCheck (model11.B 3 ++ [step11.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_6 :
    pairCheck (model11.B 6 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_7 :
    pairCheck (model11.B 7 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_8 :
    pairCheck (model11.B 8 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_9 :
    pairCheck (model11.B 9 ++ [step11.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints11 (owner : Fin 10) :
    (model11.insert step11).B owner = model12.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair12_0 :
    pairCheck (model12.B 0 ++ [step12.q]) 9000000000000 4 5 0 1 100 12 = true := by
  rfl

theorem checkedPair12_1 :
    pairCheck (model12.B 1 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_2 :
    pairCheck (model12.B 2 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_3 :
    pairCheck (model12.B 3 ++ [step12.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_6 :
    pairCheck (model12.B 6 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_7 :
    pairCheck (model12.B 7 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_8 :
    pairCheck (model12.B 8 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_9 :
    pairCheck (model12.B 9 ++ [step12.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints12 (owner : Fin 10) :
    (model12.insert step12).B owner = model13.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair13_1 :
    pairCheck (model13.B 1 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_2 :
    pairCheck (model13.B 2 ++ [step13.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_4 :
    pairCheck (model13.B 4 ++ [step13.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair13_5 :
    pairCheck (model13.B 5 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_6 :
    pairCheck (model13.B 6 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_7 :
    pairCheck (model13.B 7 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_8 :
    pairCheck (model13.B 8 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_9 :
    pairCheck (model13.B 9 ++ [step13.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints13 (owner : Fin 10) :
    (model13.insert step13).B owner = model14.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair14_0 :
    pairCheck (model14.B 0 ++ [step14.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair14_1 :
    pairCheck (model14.B 1 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_2 :
    pairCheck (model14.B 2 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_3 :
    pairCheck (model14.B 3 ++ [step14.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair14_5 :
    pairCheck (model14.B 5 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_6 :
    pairCheck (model14.B 6 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_7 :
    pairCheck (model14.B 7 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_9 :
    pairCheck (model14.B 9 ++ [step14.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints14 (owner : Fin 10) :
    (model14.insert step14).B owner = model15.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair15_1 :
    pairCheck (model15.B 1 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_2 :
    pairCheck (model15.B 2 ++ [step15.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_5 :
    pairCheck (model15.B 5 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_6 :
    pairCheck (model15.B 6 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_7 :
    pairCheck (model15.B 7 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_9 :
    pairCheck (model15.B 9 ++ [step15.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints15 (owner : Fin 10) :
    (model15.insert step15).B owner = model16.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Sint170000180000
