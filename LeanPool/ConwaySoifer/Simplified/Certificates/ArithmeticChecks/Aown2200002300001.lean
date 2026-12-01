/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown220000230000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown2200002300001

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

namespace ConwaySoifer.Simplified.Certificates.Aown220000230000

open ConwaySoifer.Certificates

theorem checkedPair8_1 :
    pairCheck (model8.B 1 ++ [step8.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_2 :
    pairCheck (model8.B 2 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_3 :
    pairCheck (model8.B 3 ++ [step8.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_7 :
    pairCheck (model8.B 7 ++ [step8.q]) 9000000000000 1 4 0 1 100 12 = true := by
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

theorem checkedPair9_1 :
    pairCheck (model9.B 1 ++ [step9.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_2 :
    pairCheck (model9.B 2 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_3 :
    pairCheck (model9.B 3 ++ [step9.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_4 :
    pairCheck (model9.B 4 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_7 :
    pairCheck (model9.B 7 ++ [step9.q]) 9000000000000 1 4 0 1 100 12 = true := by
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

theorem checkedPair10_1 :
    pairCheck (model10.B 1 ++ [step10.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_2 :
    pairCheck (model10.B 2 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_3 :
    pairCheck (model10.B 3 ++ [step10.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_4 :
    pairCheck (model10.B 4 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_7 :
    pairCheck (model10.B 7 ++ [step10.q]) 9000000000000 1 4 0 1 100 12 = true := by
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

theorem checkedPair11_1 :
    pairCheck (model11.B 1 ++ [step11.q]) 9000000000000 2 3 0 1 100 12 = true := by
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
    pairCheck (model11.B 7 ++ [step11.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair11_8 :
    pairCheck (model11.B 8 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_9 :
    pairCheck (model11.B 9 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints11 (owner : Fin 10) :
    (model11.insert step11).B owner = model12.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair12_3 :
    pairCheck (model12.B 3 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_4 :
    pairCheck (model12.B 4 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_5 :
    pairCheck (model12.B 5 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_6 :
    pairCheck (model12.B 6 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_8 :
    pairCheck (model12.B 8 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_9 :
    pairCheck (model12.B 9 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints12 (owner : Fin 10) :
    (model12.insert step12).B owner = model13.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair13_3 :
    pairCheck (model13.B 3 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_4 :
    pairCheck (model13.B 4 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_5 :
    pairCheck (model13.B 5 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_6 :
    pairCheck (model13.B 6 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_8 :
    pairCheck (model13.B 8 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_9 :
    pairCheck (model13.B 9 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints13 (owner : Fin 10) :
    (model13.insert step13).B owner = model14.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair14_3 :
    pairCheck (model14.B 3 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_4 :
    pairCheck (model14.B 4 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_5 :
    pairCheck (model14.B 5 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_6 :
    pairCheck (model14.B 6 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_7 :
    pairCheck (model14.B 7 ++ [step14.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair14_8 :
    pairCheck (model14.B 8 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_9 :
    pairCheck (model14.B 9 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints14 (owner : Fin 10) :
    (model14.insert step14).B owner = model15.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair15_2 :
    pairCheck (model15.B 2 ++ [step15.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair15_3 :
    pairCheck (model15.B 3 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_4 :
    pairCheck (model15.B 4 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_5 :
    pairCheck (model15.B 5 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_7 :
    pairCheck (model15.B 7 ++ [step15.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair15_8 :
    pairCheck (model15.B 8 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_9 :
    pairCheck (model15.B 9 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints15 (owner : Fin 10) :
    (model15.insert step15).B owner = model16.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness8Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([7395000000000, -9000000000000], [945000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([1980000000000, 9000000000000],
      [1980000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([3015000000000,
      9000000000000], [6360000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next
      ([1035000000000], [8340000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-945000000000,
      -9000000000000], [8340000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-6360000000000, 9000000000000], [9375000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.next ([-8340000000000], [9375000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal
      (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness8Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6360000000000, -9000000000000], [1605000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([1980000000000, 9000000000000],
      [1980000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2355000000000,
      9000000000000], [5985000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next
      ([375000000000], [7965000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1605000000000,
      -9000000000000], [7965000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-1980000000000,
      -9000000000000], [3960000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-5985000000000, 9000000000000], [8340000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-7965000000000], [8340000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness8Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([7965000000000], [660000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([5985000000000, -9000000000000], [2640000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1320000000000, 9000000000000],
      [6645000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-660000000000],
      [8625000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2640000000000, -9000000000000],
      [8625000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1980000000000, -9000000000000],
      [3960000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-6645000000000,
      9000000000000], [7965000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness9Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6480000000000, -9000000000000], [1440000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([1980000000000, 9000000000000],
      [1980000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2520000000000,
      9000000000000], [5940000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next
      ([540000000000], [7920000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1440000000000,
      -9000000000000], [7920000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-1980000000000,
      -9000000000000], [3960000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-5940000000000, 9000000000000], [8460000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-7920000000000], [8460000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness9Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([7920000000000], [540000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([5940000000000, -9000000000000], [2520000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1440000000000, 9000000000000],
      [6480000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-540000000000],
      [8460000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2520000000000, -9000000000000],
      [8460000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1980000000000, -9000000000000],
      [3960000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-6480000000000,
      9000000000000], [7920000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness10Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6561000000000, -9000000000000], [1359000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([1980000000000, 9000000000000],
      [1980000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2601000000000,
      9000000000000], [5940000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next
      ([621000000000], [7920000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1359000000000,
      -9000000000000], [7920000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-1980000000000,
      -9000000000000], [3960000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-5940000000000, 9000000000000], [8541000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-7920000000000], [8541000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness10Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([7920000000000], [459000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([5940000000000, -9000000000000], [2439000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1521000000000, 9000000000000],
      [6399000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-459000000000],
      [8379000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2439000000000, -9000000000000],
      [8379000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1980000000000, -9000000000000],
      [3960000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-6399000000000,
      9000000000000], [7920000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness11Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7020000000000], [1980000000000]) (some (0, 3,
      1)) (some (0, 3, 1)) (.next ([7020000000000, -9000000000000], [1980000000000, 9000000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([5040000000000, -9000000000000], [1980000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([5040000000000, -9000000000000],
      [3960000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([1980000000000,
      9000000000000], [1980000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0,
      9000000000000], [7020000000000, -9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0,
      0], [1980000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-1980000000000], [9000000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([-1980000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-1980000000000, -9000000000000], [7020000000000, 0]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-3960000000000, -9000000000000], [9000000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (0, 3, 2))
      (some (3, 3, 2)) (.next ([-7020000000000, 9000000000000], [7020000000000, 0]) (some (3, 3, 2))
      (some (3, 3, 2)) (.terminal (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness11Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([7020000000000, -9000000000000], [0,
      9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000],
      [1980000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([3960000000000,
      9000000000000], [5040000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next
      ([1980000000000], [7020000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, -9000000000000],
      [7020000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-1980000000000, -9000000000000],
      [3960000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-5040000000000,
      9000000000000], [9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([-7020000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1,
      3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness12Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1539000000000], [81000000000]) (some (12, 3,
      12)) (some (12, 3, 12)) (.next ([1539000000000], [162000000000]) (some (12, 3, 12)) (some (12,
      3, 12)) (.next ([2640000000000], [375000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([1035000000000], [195000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([2520000000000], [540000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([1080000000000], [315000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([1080000000000], [396000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([480000000000], [180000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([6006000000000], [2535000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([1980000000000], [855000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([6240000000000],
      [2760000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([6420000000000], [2955000000000])
      (some (9, 3, 12)) (some (9, 3, 12)) (.next ([1314000000000], [621000000000]) (some (9, 3, 12))
      (some (9, 3, 12)) (.next ([6465000000000], [3156000000000]) (some (9, 3, 12)) (some (9, 3,
      12)) (.next ([660000000000], [375000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([6240000000000], [3615000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([1605000000000], [1035000000000]) (some (9, 3, 12)) (some (9, 3, 12))
      fan12Owner0Part3))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness12Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3615000000000], [885000000000]) none none (.next
      ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) none none (.next
      ([1980000000000, 9000000000000], [2520000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([1980000000000, 9000000000000], [3615000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([0, 0], [1635000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-885000000000], [4500000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1980000000000,
      -9000000000000], [3960000000000, 18000000000000]) (some (3, 1, 2)) none (.next
      ([-2520000000000, 9000000000000], [4500000000000, 0]) none none (.next ([-3615000000000],
      [5595000000000, 9000000000000]) none none (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness12Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([3615000000000], [3405000000000, -9000000000000])
      (some (2, 0, 1)) (some (3, 0, 2)) (.next ([3615000000000], [5385000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1980000000000, 9000000000000], [5040000000000, -18000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1635000000000, -9000000000000], [5385000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [7020000000000, -9000000000000]) (some (3,
      0, 2)) (some (4, 0, 2)) (.next ([-3405000000000, 9000000000000], [7020000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5385000000000], [9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5040000000000, 18000000000000], [7020000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5385000000000, 0],
      [7020000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (0, 1, 2)) (some (4, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness13Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1539000000000], [81000000000]) (some (12, 3,
      12)) (some (12, 3, 12)) (.next ([1539000000000], [162000000000]) (some (12, 3, 12)) (some (12,
      3, 12)) (.next ([2640000000000], [375000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([1035000000000], [195000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([2520000000000], [540000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([6651000000000], [1515000000000]) (some (12, 3, 12)) (some (12, 3, 12)) (.next
      ([6885000000000], [1740000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([7065000000000], [1935000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([1080000000000], [315000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([7110000000000],
      [2136000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([1080000000000], [396000000000])
      (some (9, 3, 12)) (some (9, 3, 12)) (.next ([480000000000], [180000000000]) (some (9, 3, 12))
      (some (9, 3, 12)) (.next ([6885000000000], [2595000000000]) (some (9, 3, 12)) (some (9, 3,
      12)) (.next ([1980000000000], [855000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([6690000000000], [2970000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([1314000000000], [621000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([6570000000000],
      [3135000000000]) (some (9, 3, 12)) (some (9, 3, 12)) fan13Owner0Part3))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness13Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2970000000000], [1905000000000]) none none
      (.next ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) none none (.next
      ([1980000000000, 9000000000000], [2520000000000, -9000000000000]) none none (.next
      ([1605000000000, 9000000000000], [2970000000000]) none none (.next ([0], [6480000000000,
      9000000000000]) none none (.next ([-1905000000000], [4875000000000]) (some (3, 1, 2)) none
      (.next ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) none none (.next
      ([-2520000000000, 9000000000000], [4500000000000, 0]) none none (.next ([-2970000000000],
      [4575000000000, 9000000000000]) none none (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness13Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([615000000000, -9000000000000], [375000000000,
      0]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2970000000000], [4425000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2970000000000], [6405000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000], [5040000000000,
      -18000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000],
      [7020000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000,
      -9000000000000], [6405000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [7020000000000, -9000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([-375000000000, 0],
      [990000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4425000000000,
      9000000000000], [7395000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-6405000000000], [9375000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5040000000000,
      18000000000000], [7020000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-7020000000000, 9000000000000], [9000000000000, 0]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-6405000000000, 0], [7395000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness14Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([8295000000000], [201000000000]) (some (9, 3,
      12)) (some (9, 3, 12)) (.next ([1539000000000], [81000000000]) (some (9, 3, 12)) (some (9, 3,
      12)) (.next ([8070000000000], [660000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([1539000000000], [162000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([5235000000000],
      [660000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([7875000000000], [1035000000000])
      (some (9, 3, 12)) (some (9, 3, 12)) (.next ([2640000000000], [375000000000]) (some (9, 3, 12))
      (some (9, 3, 12)) (.next ([7755000000000], [1200000000000]) (some (9, 3, 12)) (some (9, 3,
      12)) (.next ([1035000000000], [195000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([7215000000000], [1515000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([2520000000000], [540000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([6840000000000],
      [1695000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([6675000000000], [1740000000000])
      (some (9, 3, 12)) (some (9, 3, 12)) (.next ([6594000000000], [1740000000000]) (some (9, 3,
      12)) (some (9, 3, 12)) (.next ([1080000000000], [315000000000]) (some (9, 3, 12)) (some (9, 3,
      12)) fan14Owner0Part3))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness14Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([8340000000000, 0], [855000000000,
      9000000000000]) (some (0, 0, 4)) none (.next ([1125000000000, 0], [195000000000,
      9000000000000]) none none (.next ([6405000000000, 0], [1605000000000, 9000000000000]) (some
      (0, 4, 4)) (some (0, 4, 4)) (.next ([7020000000000, -9000000000000], [1980000000000,
      9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([5385000000000, 0], [1980000000000,
      9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([615000000000, -9000000000000],
      [375000000000, 0]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([750000000000], [1185000000000])
      (some (0, 4, 4)) (some (0, 4, 4)) (.next ([1125000000000], [1830000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([375000000000], [645000000000]) (some (0, 4, 1)) (some (0, 4, 1))
      (.next ([1125000000000], [7215000000000]) (some (0, 4, 1)) (some (0, 4, 2)) (.next
      ([375000000000], [6030000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-855000000000,
      -9000000000000], [9195000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 3)) (.next
      ([-195000000000, -9000000000000], [1320000000000, 9000000000000]) (some (0, 4, 3)) (some (0,
      4, 3)) (.next ([-1605000000000, -9000000000000], [8010000000000, 9000000000000]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-1980000000000, -9000000000000], [9000000000000, 0]) (some (0,
      4, 3)) (some (0, 4, 3)) (.next ([-1980000000000, -9000000000000], [7365000000000,
      9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-375000000000, 0], [990000000000,
      -9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-1185000000000], [1935000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-1830000000000], [2955000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-645000000000], [1020000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([-7215000000000], [8340000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-6030000000000], [6405000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.terminal (some (0, 4,
      3)) (some (0, 4, 0)) (some (0, 4, 3)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness15Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1539000000000], [81000000000]) (some (9, 3, 12))
      (some (9, 3, 12)) (.next ([1539000000000], [162000000000]) (some (9, 3, 12)) (some (9, 3, 12))
      (.next ([2640000000000], [375000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([1035000000000], [195000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([2520000000000],
      [540000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([1080000000000], [315000000000])
      (some (9, 3, 12)) (some (9, 3, 12)) (.next ([1080000000000], [396000000000]) (some (9, 3, 12))
      (some (9, 3, 12)) (.next ([480000000000], [180000000000]) (some (9, 3, 12)) (some (9, 3, 12))
      (.next ([1980000000000], [855000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next
      ([1314000000000], [621000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([660000000000],
      [375000000000]) (some (9, 3, 12)) (some (9, 3, 12)) (.next ([1605000000000], [1035000000000])
      (some (9, 3, 12)) (some (9, 3, 12)) (.next ([705000000000], [495000000000]) (some (9, 3, 12))
      (some (9, 3, 12)) (.next ([315000000000], [225000000000]) (some (9, 3, 12)) (some (9, 3, 12))
      (.next ([1440000000000], [1080000000000]) (some (9, 3, 12)) (some (9, 4, 12)) (.next
      ([1359000000000], [1080000000000]) (some (9, 4, 12)) (some (9, 4, 12)) (.next ([705000000000],
      [576000000000]) (some (9, 4, 12)) (some (9, 4, 12)) fan15Owner0Part3))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness15Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1125000000000, 0], [195000000000,
      9000000000000]) none none (.next ([3390000000000, 0], [1980000000000, 9000000000000]) none
      none (.next ([2265000000000], [1785000000000]) (some (3, 4, 3)) (some (3, 4, 3)) (.next
      ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) (some (3, 4, 3)) (some (3, 4,
      3)) (.next ([1980000000000, 9000000000000], [2520000000000, -9000000000000]) (some (3, 4, 3))
      (some (3, 4, 3)) (.next ([855000000000, 9000000000000], [1785000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([1785000000000], [3840000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([0], [6480000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-195000000000, -9000000000000], [1320000000000, 9000000000000]) (some (0, 4, 3)) (some (0,
      4, 3)) (.next ([-1980000000000, -9000000000000], [5370000000000, 9000000000000]) (some (0, 4,
      3)) (some (1, 4, 3)) (.next ([-1785000000000], [4050000000000]) (some (1, 4, 3)) (some (1, 4,
      3)) (.next ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (1, 4,
      3)) (some (4, 4, 3)) (.next ([-2520000000000, 9000000000000], [4500000000000, 0]) (some (4, 4,
      3)) (some (4, 4, 3)) (.next ([-1785000000000], [2640000000000, 9000000000000]) (some (4, 4,
      3)) none (.next ([-3840000000000], [5625000000000]) none none (.terminal none none
      none)))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown220000230000
