/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown120000130000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1200001300000

public import LeanPool.ConwaySoifer.Simplified.Certificates.ArithmeticChecks.Aown1200001300000Split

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

namespace ConwaySoifer.Simplified.Certificates.Aown120000130000

open ConwaySoifer.Certificates

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints0 (owner : Fin 10) :
    (model0.insert step0).B owner = model1.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints1 (owner : Fin 10) :
    (model1.insert step1).B owner = model2.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints2 (owner : Fin 10) :
    (model2.insert step2).B owner = model3.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly3_0
    (tail0 :
    fan3Owner0Part0.check (model3.B 0 ++ [step3.q]) 9000000000000
      (model3.caps 0) 0 1 100 12
      ([313200000000, 2610000000000], [313200000000, 2610000000000]) = true) :
    ExclusionHint.check (model3.B 0 ++ [step3.q]) 9000000000000
      (model3.caps 0) (model3.ord 0) 12 (.witnessedFan witnessForExcluded3Owner0)
      0 1 100 = true := by
  delta witnessForExcluded3Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints3 (owner : Fin 10) :
    (model3.insert step3).B owner = model4.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly4_0
    (tail0 :
    fan4Owner0Part0.check (model4.B 0 ++ [step4.q]) 9000000000000
      (model4.caps 0) 0 1 100 12
      ([7186800000000, -2610000000000], [1706400000000, 5220000000000]) = true) :
    ExclusionHint.check (model4.B 0 ++ [step4.q]) 9000000000000
      (model4.caps 0) (model4.ord 0) 12 (.witnessedFan witnessForExcluded4Owner0)
      0 1 100 = true := by
  delta witnessForExcluded4Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints4 (owner : Fin 10) :
    (model4.insert step4).B owner = model5.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly5_0
    (tail0 :
    fan5Owner0Part0.check (model5.B 0 ++ [step5.q]) 9000000000000
      (model5.caps 0) 0 1 100 12
      ([7093200000000, 2610000000000], [2533200000000, 2610000000000]) = true) :
    ExclusionHint.check (model5.B 0 ++ [step5.q]) 9000000000000
      (model5.caps 0) (model5.ord 0) 12 (.witnessedFan witnessForExcluded5Owner0)
      0 1 100 = true := by
  delta witnessForExcluded5Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints5 (owner : Fin 10) :
    (model5.insert step5).B owner = model6.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints6 (owner : Fin 10) :
    (model6.insert step6).B owner = model7.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints7 (owner : Fin 10) :
    (model7.insert step7).B owner = model8.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Aown120000130000
