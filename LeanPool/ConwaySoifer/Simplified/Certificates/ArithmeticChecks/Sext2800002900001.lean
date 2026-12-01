/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module


meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext2800002900001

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

namespace ConwaySoifer.Simplified.Certificates.Sext280000290000

open ConwaySoifer.Certificates

theorem checkedPair8_2 :
    pairCheck (model8.B 2 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_3 :
    pairCheck (model8.B 3 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_4 :
    pairCheck (model8.B 4 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_7 :
    pairCheck (model8.B 7 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_8 :
    pairCheck (model8.B 8 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_9 :
    pairCheck (model8.B 9 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints8 (owner : Fin 10) :
    (model8.insert step8).B owner = model9.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair9_2 :
    pairCheck (model9.B 2 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_3 :
    pairCheck (model9.B 3 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_4 :
    pairCheck (model9.B 4 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_7 :
    pairCheck (model9.B 7 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_8 :
    pairCheck (model9.B 8 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_9 :
    pairCheck (model9.B 9 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints9 (owner : Fin 10) :
    (model9.insert step9).B owner = model10.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair10_2 :
    pairCheck (model10.B 2 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_3 :
    pairCheck (model10.B 3 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_4 :
    pairCheck (model10.B 4 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_5 :
    pairCheck (model10.B 5 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_7 :
    pairCheck (model10.B 7 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_8 :
    pairCheck (model10.B 8 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_9 :
    pairCheck (model10.B 9 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints10 (owner : Fin 10) :
    (model10.insert step10).B owner = model11.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair11_0 :
    pairCheck (model11.B 0 ++ [step11.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair11_1 :
    pairCheck (model11.B 1 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_2 :
    pairCheck (model11.B 2 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_3 :
    pairCheck (model11.B 3 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_4 :
    pairCheck (model11.B 4 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_5 :
    pairCheck (model11.B 5 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_7 :
    pairCheck (model11.B 7 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_8 :
    pairCheck (model11.B 8 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints11 (owner : Fin 10) :
    (model11.insert step11).B owner = model12.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair12_0 :
    pairCheck (model12.B 0 ++ [step12.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair12_1 :
    pairCheck (model12.B 1 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_2 :
    pairCheck (model12.B 2 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_3 :
    pairCheck (model12.B 3 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_4 :
    pairCheck (model12.B 4 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_5 :
    pairCheck (model12.B 5 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_7 :
    pairCheck (model12.B 7 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_8 :
    pairCheck (model12.B 8 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints12 (owner : Fin 10) :
    (model12.insert step12).B owner = model13.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair13_1 :
    pairCheck (model13.B 1 ++ [step13.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_5 :
    pairCheck (model13.B 5 ++ [step13.q]) 9000000000000 1 3 0 1 100 12 = true := by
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

theorem checkedPair14_1 :
    pairCheck (model14.B 1 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_2 :
    pairCheck (model14.B 2 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_3 :
    pairCheck (model14.B 3 ++ [step14.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair14_4 :
    pairCheck (model14.B 4 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_6 :
    pairCheck (model14.B 6 ++ [step14.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_7 :
    pairCheck (model14.B 7 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_8 :
    pairCheck (model14.B 8 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints14 (owner : Fin 10) :
    (model14.insert step14).B owner = model15.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair15_1 :
    pairCheck (model15.B 1 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_2 :
    pairCheck (model15.B 2 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_3 :
    pairCheck (model15.B 3 ++ [step15.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair15_4 :
    pairCheck (model15.B 4 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_6 :
    pairCheck (model15.B 6 ++ [step15.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_7 :
    pairCheck (model15.B 7 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_8 :
    pairCheck (model15.B 8 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints15 (owner : Fin 10) :
    (model15.insert step15).B owner = model16.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness8Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3750000000000], [2520000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2520000000000, 9000000000000], [2520000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3750000000000], [5040000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([1230000000000, -9000000000000], [7560000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [2520000000000, 9000000000000]) none
      none (.next ([-2520000000000, 9000000000000], [6270000000000, -9000000000000]) none none
      (.next ([-2520000000000, -9000000000000], [5040000000000, 18000000000000]) (some (3, 1, 0))
      (some (3, 1, 0)) (.next ([-5040000000000], [8790000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.next ([-7560000000000, -9000000000000], [8790000000000, 0]) (some (3, 1, 0)) (some (3, 1,
      0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness8Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([7770000000000, 9000000000000], [1440000000000,
      -9000000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([5250000000000], [3960000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([2520000000000, 9000000000000], [2520000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([2730000000000, -9000000000000],
      [3960000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0], [2520000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1440000000000, 9000000000000],
      [9210000000000, 0]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3960000000000],
      [9210000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2520000000000, -9000000000000],
      [5040000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-3960000000000,
      0], [6690000000000, -9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 3, 3)) (some (0, 3, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness8Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2730000000000, 9000000000000], [1230000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([3750000000000], [2520000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([2520000000000, 9000000000000],
      [6480000000000, -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([210000000000],
      [3750000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2520000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-1230000000000, 9000000000000],
      [3960000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2520000000000, 9000000000000],
      [6270000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6480000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3750000000000], [3960000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness9Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3360000000000], [2745000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2520000000000, 9000000000000], [2520000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3360000000000], [5265000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([840000000000, -9000000000000], [7785000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [2520000000000, 9000000000000]) none
      none (.next ([-2745000000000, 9000000000000], [6105000000000, -9000000000000]) none none
      (.next ([-2520000000000, -9000000000000], [5040000000000, 18000000000000]) (some (3, 1, 0))
      (some (3, 1, 0)) (.next ([-5265000000000], [8625000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.next ([-7785000000000, -9000000000000], [8625000000000, 0]) (some (3, 1, 0)) (some (3, 1,
      0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness9Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([8160000000000, 9000000000000], [1215000000000,
      -9000000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([5640000000000], [3735000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([2520000000000, 9000000000000], [2520000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([3120000000000, -9000000000000],
      [3735000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0], [2520000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1215000000000, 9000000000000],
      [9375000000000, 0]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3735000000000],
      [9375000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2520000000000, -9000000000000],
      [5040000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-3735000000000,
      0], [6855000000000, -9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 3, 3)) (some (0, 3, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness9Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2895000000000, 9000000000000], [840000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([3360000000000], [2745000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([2520000000000, 9000000000000],
      [6480000000000, -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([375000000000],
      [3360000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2520000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-840000000000, 9000000000000],
      [3735000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2745000000000, 9000000000000],
      [6105000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6480000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3360000000000], [3735000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness10Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3000000000000], [2520000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2520000000000, 9000000000000], [2520000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3000000000000], [5040000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([480000000000, -9000000000000], [7560000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [2520000000000, 9000000000000]) none
      none (.next ([-2520000000000, 9000000000000], [5520000000000, -9000000000000]) none none
      (.next ([-2520000000000, -9000000000000], [5040000000000, 18000000000000]) (some (3, 1, 0))
      (some (3, 1, 0)) (.next ([-5040000000000], [8040000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.next ([-7560000000000, -9000000000000], [8040000000000, 0]) (some (3, 1, 0)) (some (3, 1,
      0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness10Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([3480000000000, 9000000000000], [480000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([3000000000000], [2520000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([2520000000000, 9000000000000],
      [6480000000000, -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([960000000000],
      [3000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2520000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-480000000000, 9000000000000],
      [3960000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2520000000000, 9000000000000],
      [5520000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6480000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3000000000000], [3960000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness11Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([1395000000000, 0], [0, 9000000000000]) (some (2,
      0, 1)) (some (2, 0, 2)) (.next ([1125000000000], [1395000000000]) (some (2, 0, 2)) (some (2,
      3, 2)) (.next ([2520000000000, 9000000000000], [6480000000000, -9000000000000]) (some (2, 3,
      2)) (some (2, 3, 2)) (.next ([1125000000000], [7875000000000, -9000000000000]) (some (0, 3,
      2)) (some (0, 3, 2)) (.next ([0, 0], [2520000000000, 9000000000000]) (some (0, 3, 2)) (some
      (0, 3, 2)) (.next ([0, -9000000000000], [1395000000000, 9000000000000]) (some (0, 3, 2)) (some
      (0, 3, 2)) (.next ([-1395000000000], [2520000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-6480000000000, 9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-7875000000000, 9000000000000], [9000000000000, -9000000000000]) (some (0, 1, 2)) (some (0,
      1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness12Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([1665000000000, 0], [855000000000,
      9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2520000000000, 9000000000000],
      [6480000000000, -9000000000000]) (some (2, 0, 2)) (some (2, 3, 2)) (.next ([0, 0],
      [2520000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-855000000000,
      -9000000000000], [2520000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-6480000000000, 9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (0, 3, 2))
      (.terminal (some (0, 3, 2)) (some (0, 1, 2)) (some (0, 3, 2)))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness13Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([7620000000000], [210000000000]) (some (11, 2,
      5)) (some (11, 2, 5)) (.next ([7845000000000], [375000000000]) (some (11, 2, 5)) (some (11, 2,
      5)) (.next ([1635000000000], [90000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6300000000000], [450000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5880000000000],
      [585000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6105000000000], [750000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5790000000000], [720000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([7620000000000], [960000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([330000000000], [45000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6015000000000], [885000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5550000000000],
      [960000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5775000000000], [1125000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([1635000000000], [330000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([5880000000000], [1335000000000]) (some (11, 2, 5)) (some (11, 2,
      5)) (.next ([5790000000000], [1470000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan13Owner0Part3))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness14Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1635000000000], [90000000000]) (some (8, 11, 5))
      (some (8, 11, 5)) (.next ([6300000000000], [450000000000]) (some (8, 11, 5)) (some (8, 11, 5))
      (.next ([5880000000000], [585000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next
      ([6105000000000], [750000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([5790000000000],
      [720000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([330000000000], [45000000000])
      (some (8, 11, 5)) (some (8, 11, 5)) (.next ([6015000000000], [885000000000]) (some (8, 11, 5))
      (some (8, 11, 5)) (.next ([5550000000000], [960000000000]) (some (8, 11, 5)) (some (8, 11, 5))
      (.next ([5775000000000], [1125000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next
      ([1635000000000], [330000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([5880000000000],
      [1335000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([5790000000000], [1470000000000])
      (some (8, 11, 5)) (some (8, 11, 5)) (.next ([4665000000000], [1425000000000]) (some (8, 11,
      5)) (some (8, 11, 5)) (.next ([5550000000000], [1710000000000]) (some (8, 11, 5)) (some (8,
      11, 5)) (.next ([4530000000000], [1470000000000]) (some (8, 11, 5)) (some (8, 11, 5))
      fan14Owner0Part3))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness14Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([6480000000000], [1125000000000]) (some (4, 0,
      1)) (some (4, 1, 2)) (.next ([5040000000000, 0], [1815000000000, -9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.next ([1770000000000], [1440000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([5040000000000], [4335000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([2040000000000], [2295000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([2520000000000,
      9000000000000], [4815000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([270000000000], [855000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1395000000000,
      9000000000000], [5085000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0,
      0], [2520000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-1125000000000], [7605000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-1815000000000,
      9000000000000], [6855000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-1440000000000], [3210000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-4335000000000], [9375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-2295000000000], [4335000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-4815000000000,
      9000000000000], [7335000000000, 0]) (some (0, 1, 2)) (some (0, 1, 4)) (.next ([-855000000000],
      [1125000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-5085000000000, 9000000000000],
      [6480000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1, 4)) (some (0, 1,
      4)) (some (0, 1, 4)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness15Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1635000000000], [90000000000]) (some (8, 11, 5))
      (some (8, 11, 5)) (.next ([6300000000000], [450000000000]) (some (8, 11, 5)) (some (8, 11, 5))
      (.next ([5880000000000], [585000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next
      ([6105000000000], [750000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([5790000000000],
      [720000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([330000000000], [45000000000])
      (some (8, 11, 5)) (some (8, 11, 5)) (.next ([6015000000000], [885000000000]) (some (8, 11, 5))
      (some (8, 11, 5)) (.next ([5550000000000], [960000000000]) (some (8, 11, 5)) (some (8, 11, 5))
      (.next ([5775000000000], [1125000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next
      ([1635000000000], [330000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([5880000000000],
      [1335000000000]) (some (8, 11, 5)) (some (8, 11, 5)) (.next ([5790000000000], [1470000000000])
      (some (8, 11, 5)) (some (8, 11, 5)) (.next ([4665000000000], [1425000000000]) (some (8, 11,
      5)) (some (8, 11, 5)) (.next ([5550000000000], [1710000000000]) (some (8, 11, 5)) (some (8,
      11, 5)) (.next ([4530000000000], [1470000000000]) (some (8, 11, 5)) (some (8, 11, 5))
      fan15Owner0Part3))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness15Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([6480000000000], [1125000000000]) (some (4, 0,
      1)) (some (4, 1, 2)) (.next ([5070000000000, 0], [1410000000000, -9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.next ([5070000000000], [3930000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([1395000000000], [1410000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([1665000000000], [2265000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([2520000000000,
      9000000000000], [4815000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([270000000000], [855000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1395000000000,
      9000000000000], [5085000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0,
      0], [2520000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-1125000000000], [7605000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-1410000000000,
      9000000000000], [6480000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-3930000000000], [9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-1410000000000], [2805000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-2265000000000], [3930000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-4815000000000,
      9000000000000], [7335000000000, 0]) (some (0, 1, 2)) (some (0, 1, 4)) (.next ([-855000000000],
      [1125000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-5085000000000, 9000000000000],
      [6480000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1, 4)) (some (0, 1,
      4)) (some (0, 1, 4)))))))))))))))))))))


/-- Exact witnesses for the two subintervals of this exclusion. -/
@[expose] def splitWitness13Owner2 : ExclusionHint :=
    (.split (0) (2) (3) (300) (.witnessedFan (.next ([5100000000000,
      9000000000000], [3900000000000, -9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([2520000000000, 9000000000000], [2520000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3,
      1)) (.next ([2580000000000], [6420000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([60000000000, -9000000000000], [6420000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0,
      0], [2520000000000, 9000000000000]) (some (0, 3, 1)) (some (3, 3, 1)) (.next ([-3900000000000,
      9000000000000], [9000000000000, 0]) (some (3, 3, 1)) (some (3, 3, 2)) (.next ([-2520000000000,
      -9000000000000], [5040000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-6420000000000], [9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-6420000000000,
      0], [6480000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))) (.witnessedFan (.next ([6480000000000,
      -9000000000000], [-60000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([5100000000000, 9000000000000], [3900000000000, -9000000000000]) (some (0, 3, 1)) (some (0,
      3, 1)) (.next ([2520000000000, 9000000000000], [2520000000000, 9000000000000]) (some (0, 3,
      1)) (some (0, 3, 1)) (.next ([2580000000000], [6420000000000]) (some (0, 3, 1)) (some (0, 3,
      1)) (.next ([0, 0], [2520000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([60000000000, -9000000000000], [6420000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next
      ([-3900000000000, 9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (3, 3, 2)) (.next
      ([-2520000000000, -9000000000000], [5040000000000, 18000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-6420000000000], [9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal
      (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))))

/-- Verify the two closed checks before composing the interval split. -/
theorem checkedSplit13_2 :
    ExclusionHint.check (model13.B 2 ++ [step13.q]) 9000000000000
      (model13.caps 2) (model13.ord 2) 12 splitWitness13Owner2 0 1 100 = true := by
  delta splitWitness13Owner2
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

/-- Exact witnesses for the two subintervals of this exclusion. -/
@[expose] def splitWitness13Owner4 : ExclusionHint :=
    (.split (0) (2) (3) (300) (.witnessedFan (.next ([6420000000000],
      [60000000000, -9000000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([6420000000000],
      [2580000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2520000000000, 9000000000000],
      [2520000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([3900000000000,
      -9000000000000], [5100000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0,
      0], [2520000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-60000000000,
      9000000000000], [6480000000000, -9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2580000000000], [9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2520000000000,
      -9000000000000], [5040000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-5100000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3))
      (.terminal (some (0, 1, 3)) (some (0, 3, 3)) (some (0, 3, 3))))))))))))) (.witnessedFan (.next
      ([6420000000000], [2580000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([2520000000000,
      9000000000000], [2520000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next
      ([3900000000000, -9000000000000], [5100000000000, 9000000000000]) (some (2, 1, 3)) (some (2,
      1, 3)) (.next ([-60000000000, 9000000000000], [6480000000000, -9000000000000]) (some (2, 1,
      3)) (some (2, 1, 3)) (.next ([0, 0], [2520000000000, 9000000000000]) (some (2, 1, 3)) (some
      (2, 1, 3)) (.next ([-2580000000000], [9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2520000000000, -9000000000000], [5040000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-5100000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some
      (0, 1, 3)) (.next ([-6480000000000, 9000000000000], [6420000000000]) (some (0, 1, 3)) (some
      (0, 3, 3)) (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))))

/-- Verify the two closed checks before composing the interval split. -/
theorem checkedSplit13_4 :
    ExclusionHint.check (model13.B 4 ++ [step13.q]) 9000000000000
      (model13.caps 4) (model13.ord 4) 12 splitWitness13Owner4 0 1 100 = true := by
  delta splitWitness13Owner4
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end ConwaySoifer.Simplified.Certificates.Sext280000290000
