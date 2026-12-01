/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown150000160000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1500001600003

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

namespace ConwaySoifer.Simplified.Certificates.Aown150000160000

open ConwaySoifer.Certificates

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan24Owner0Part3Checks0Verification :
    fan24Owner0Part0.check (model24.B 0 ++ [step24.q]) 9000000000000
      (model24.caps 0) 0 1 100 12
      ([-1005000000000], [2880000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly24_0
    (tail0 :
    fan24Owner0Part3.check (model24.B 0 ++ [step24.q]) 9000000000000
      (model24.caps 0) 0 1 100 12
      ([4275000000000], [45000000000]) = true) :
    ExclusionHint.check (model24.B 0 ++ [step24.q]) 9000000000000
      (model24.caps 0) (model24.ord 0) 12 (.witnessedFan witnessForExcluded24Owner0)
      0 1 100 = true := by
  delta witnessForExcluded24Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan24Owner4Part0Verification :
    fan24Owner4Part0.check (model24.B 4 ++ [step24.q]) 9000000000000
      (model24.caps 4) 0 1 100 12
      ([4875000000000], [3450000000000, -9000000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly24_4
    (tail0 :
    fan24Owner4Part0.check (model24.B 4 ++ [step24.q]) 9000000000000
      (model24.caps 4) 0 1 100 12
      ([4875000000000], [3450000000000, -9000000000000]) = true) :
    ExclusionHint.check (model24.B 4 ++ [step24.q]) 9000000000000
      (model24.caps 4) (model24.ord 4) 12 (.witnessedFan witnessForExcluded24Owner4)
      0 1 100 = true := by
  delta witnessForExcluded24Owner4
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints24 (owner : Fin 10) :
    (model24.insert step24).B owner = model25.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints25 (owner : Fin 10) :
    (model25.insert step25).B owner = model26.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan26Owner0Part3Checks0Verification :
    fan26Owner0Part0.check (model26.B 0 ++ [step26.q]) 9000000000000
      (model26.caps 0) 0 1 100 12
      ([-3000000000000], [9450000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly26_0
    (tail0 :
    fan26Owner0Part3.check (model26.B 0 ++ [step26.q]) 9000000000000
      (model26.caps 0) 0 1 100 12
      ([2250000000000], [45000000000]) = true) :
    ExclusionHint.check (model26.B 0 ++ [step26.q]) 9000000000000
      (model26.caps 0) (model26.ord 0) 12 (.witnessedFan witnessForExcluded26Owner0)
      0 1 100 = true := by
  delta witnessForExcluded26Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints26 (owner : Fin 10) :
    (model26.insert step26).B owner = model27.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan27Owner0Part2Checks0Verification :
    fan27Owner0Part0.check (model27.B 0 ++ [step27.q]) 9000000000000
      (model27.caps 0) 0 1 100 12
      ([-2025000000000], [8700000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly27_0
    (tail0 :
    fan27Owner0Part2.check (model27.B 0 ++ [step27.q]) 9000000000000
      (model27.caps 0) 0 1 100 12
      ([7275000000000], [1725000000000]) = true) :
    ExclusionHint.check (model27.B 0 ++ [step27.q]) 9000000000000
      (model27.caps 0) (model27.ord 0) 12 (.witnessedFan witnessForExcluded27Owner0)
      0 1 100 = true := by
  delta witnessForExcluded27Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints27 (owner : Fin 10) :
    (model27.insert step27).B owner = model28.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan28Owner0Part2Checks0Verification :
    fan28Owner0Part0.check (model28.B 0 ++ [step28.q]) 9000000000000
      (model28.caps 0) 0 1 100 12
      ([-1800000000000], [7500000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly28_0
    (tail0 :
    fan28Owner0Part2.check (model28.B 0 ++ [step28.q]) 9000000000000
      (model28.caps 0) 0 1 100 12
      ([5700000000000], [1800000000000]) = true) :
    ExclusionHint.check (model28.B 0 ++ [step28.q]) 9000000000000
      (model28.caps 0) (model28.ord 0) 12 (.witnessedFan witnessForExcluded28Owner0)
      0 1 100 = true := by
  delta witnessForExcluded28Owner0
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints28 (owner : Fin 10) :
    (model28.insert step28).B owner = model29.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan29Owner0Part7Checks0Verification :
    fan29Owner0Part0.check (model29.B 0 ++ [step29.q]) 9000000000000
      (model29.caps 0) 0 485 95100 12
      ([-3900000000000], [9750000000000]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan29Owner0Part7Checks4Verification :
    fan29Owner0Part4.check (model29.B 0 ++ [step29.q]) 9000000000000
      (model29.caps 0) 485 951 95100 12
      ([-3828000000000, -2520000000000], [9756000000000, 5040000000000]) = true := by
  decide +kernel

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints29 (owner : Fin 10) :
    (model29.insert step29).B owner = model30.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan30Owner4Part0Verification :
    fan30Owner4Part0.check (model30.B 4 ++ [step30.q]) 9000000000000
      (model30.caps 4) 0 1 100 12
      ([1350000000000, 9000000000000], [1350000000000, 9000000000000]) = true := by
  decide +kernel

/-- Assemble this fan check from the verified tail certificates. -/
theorem checkedAssembly30_4
    (tail0 :
    fan30Owner4Part0.check (model30.B 4 ++ [step30.q]) 9000000000000
      (model30.caps 4) 0 1 100 12
      ([1350000000000, 9000000000000], [1350000000000, 9000000000000]) = true) :
    ExclusionHint.check (model30.B 4 ++ [step30.q]) 9000000000000
      (model30.caps 4) (model30.ord 4) 12 (.witnessedFan witnessForExcluded30Owner4)
      0 1 100 = true := by
  delta witnessForExcluded30Owner4
  simp only [ExclusionHint.check, FanWitness.check, tail0, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints30 (owner : Fin 10) :
    (model30.insert step30).B owner = model31.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints31 (owner : Fin 10) :
    (model31.insert step31).B owner = model32.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Aown150000160000
