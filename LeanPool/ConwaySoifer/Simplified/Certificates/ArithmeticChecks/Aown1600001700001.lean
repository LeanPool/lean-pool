/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700001

public import LeanPool.ConwaySoifer.Simplified.Certificates.ArithmeticChecks.Aown1600001700001Split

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

namespace ConwaySoifer.Simplified.Certificates.Aown160000170000

open ConwaySoifer.Certificates

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan8Owner0Part0Verification :
    fan8Owner0Part0.check (model8.B 0 ++ [step8.q]) 9000000000000
      (model8.caps 0) 0 1 100 12
      ([261600000000, -2490000000000], [796800000000, 4980000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly8_0
    (tail0 :
    fan8Owner0Part0.check (model8.B 0 ++ [step8.q]) 9000000000000
      (model8.caps 0) 0 1 100 12
      ([261600000000, -2490000000000], [796800000000, 4980000000000]) = true) :
    ExclusionHint.check (model8.B 0 ++ [step8.q]) 9000000000000
      (model8.caps 0) (model8.ord 0) 12 (.witnessedFan witnessForExcluded8Owner0)
      0 1 100 = true := by
  delta witnessForExcluded8Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints8 (owner : Fin 10) :
    (model8.insert step8).B owner = model9.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints9 (owner : Fin 10) :
    (model9.insert step9).B owner = model10.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints10 (owner : Fin 10) :
    (model10.insert step10).B owner = model11.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan11Owner0Part0Verification :
    fan11Owner0Part0.check (model11.B 0 ++ [step11.q]) 9000000000000
      (model11.caps 0) 0 1 100 12
      ([398400000000, 2490000000000], [1838400000000, 2490000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly11_0
    (tail0 :
    fan11Owner0Part0.check (model11.B 0 ++ [step11.q]) 9000000000000
      (model11.caps 0) 0 1 100 12
      ([398400000000, 2490000000000], [1838400000000, 2490000000000]) = true) :
    ExclusionHint.check (model11.B 0 ++ [step11.q]) 9000000000000
      (model11.caps 0) (model11.ord 0) 12 (.witnessedFan witnessForExcluded11Owner0)
      0 1 100 = true := by
  delta witnessForExcluded11Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints11 (owner : Fin 10) :
    (model11.insert step11).B owner = model12.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints12 (owner : Fin 10) :
    (model12.insert step12).B owner = model13.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints13 (owner : Fin 10) :
    (model13.insert step13).B owner = model14.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints14 (owner : Fin 10) :
    (model14.insert step14).B owner = model15.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan15Owner0Part5Checks0Verification :
    fan15Owner0Part0.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 0 740624 318861100 12
      ([-660000000000], [2100000000000]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan15Owner0Part5Checks2Verification :
    fan15Owner0Part2.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 740624 2083888 318861100 12
      ([-1533000000000], [4785000000000]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan15Owner0Part5Checks4Verification :
    fan15Owner0Part4.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 2224 3403 340300 12
      ([-1533000000000], [4785000000000]) = true := by
  decide +kernel

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints15 (owner : Fin 10) :
    (model15.insert step15).B owner = model16.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Aown160000170000
