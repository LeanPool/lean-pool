/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext300000310000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext3000003100001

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

namespace ConwaySoifer.Simplified.Certificates.Sext300000310000

open ConwaySoifer.Certificates

theorem checkedPair8_1 :
    pairCheck (model8.B 1 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_2 :
    pairCheck (model8.B 2 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_3 :
    pairCheck (model8.B 3 ++ [step8.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair8_4 :
    pairCheck (model8.B 4 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_6 :
    pairCheck (model8.B 6 ++ [step8.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_7 :
    pairCheck (model8.B 7 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair8_8 :
    pairCheck (model8.B 8 ++ [step8.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints8 (owner : Fin 10) :
    (model8.insert step8).B owner = model9.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair9_1 :
    pairCheck (model9.B 1 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_2 :
    pairCheck (model9.B 2 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_3 :
    pairCheck (model9.B 3 ++ [step9.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair9_4 :
    pairCheck (model9.B 4 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_6 :
    pairCheck (model9.B 6 ++ [step9.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_7 :
    pairCheck (model9.B 7 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair9_8 :
    pairCheck (model9.B 8 ++ [step9.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints9 (owner : Fin 10) :
    (model9.insert step9).B owner = model10.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair10_0 :
    pairCheck (model10.B 0 ++ [step10.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair10_1 :
    pairCheck (model10.B 1 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_2 :
    pairCheck (model10.B 2 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_4 :
    pairCheck (model10.B 4 ++ [step10.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_5 :
    pairCheck (model10.B 5 ++ [step10.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair10_6 :
    pairCheck (model10.B 6 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_7 :
    pairCheck (model10.B 7 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair10_9 :
    pairCheck (model10.B 9 ++ [step10.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints10 (owner : Fin 10) :
    (model10.insert step10).B owner = model11.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair11_0 :
    pairCheck (model11.B 0 ++ [step11.q]) 9000000000000 2 7 0 1 100 12 = true := by
  rfl

theorem checkedPair11_1 :
    pairCheck (model11.B 1 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_2 :
    pairCheck (model11.B 2 ++ [step11.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair11_5 :
    pairCheck (model11.B 5 ++ [step11.q]) 9000000000000 1 4 0 1 100 12 = true := by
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
    pairCheck (model11.B 9 ++ [step11.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints11 (owner : Fin 10) :
    (model11.insert step11).B owner = model12.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair12_0 :
    pairCheck (model12.B 0 ++ [step12.q]) 9000000000000 2 7 0 1 100 12 = true := by
  rfl

theorem checkedPair12_1 :
    pairCheck (model12.B 1 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_2 :
    pairCheck (model12.B 2 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair12_3 :
    pairCheck (model12.B 3 ++ [step12.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair12_5 :
    pairCheck (model12.B 5 ++ [step12.q]) 9000000000000 2 4 0 1 100 12 = true := by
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
    pairCheck (model12.B 9 ++ [step12.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints12 (owner : Fin 10) :
    (model12.insert step12).B owner = model13.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair13_0 :
    pairCheck (model13.B 0 ++ [step13.q]) 9000000000000 2 7 0 1 100 12 = true := by
  rfl

theorem checkedPair13_1 :
    pairCheck (model13.B 1 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_2 :
    pairCheck (model13.B 2 ++ [step13.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair13_5 :
    pairCheck (model13.B 5 ++ [step13.q]) 9000000000000 1 4 0 1 100 12 = true := by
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
    pairCheck (model13.B 9 ++ [step13.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair14_6 :
    pairCheck (model14.B 6 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair14_7 :
    pairCheck (model14.B 7 ++ [step14.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair15_1 :
    pairCheck (model15.B 1 ++ [step15.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_4 :
    pairCheck (model15.B 4 ++ [step15.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair15_5 :
    pairCheck (model15.B 5 ++ [step15.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair15_6 :
    pairCheck (model15.B 6 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair15_7 :
    pairCheck (model15.B 7 ++ [step15.q]) 9000000000000 0 3 0 1 100 12 = true := by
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
@[expose] def orientationWitness8Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1842000000000, 4140000000000], [129000000000,
      -2070000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([6300000000000], [450000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([1950000000000], [150000000000]) (some (5, 7, 3))
      (some (5, 7, 3)) (.next ([5925000000000], [825000000000]) (some (5, 7, 3)) (some (5, 7, 3))
      (.next ([5775000000000], [975000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next
      ([5700000000000], [1650000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([5550000000000],
      [1800000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([600000000000], [225000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([4329000000000, -2070000000000], [2292000000000,
      4140000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([5475000000000], [4260000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([600000000000], [600000000000]) (some (5, 7, 3))
      (some (5, 7, 3)) (.next ([642000000000, 4140000000000], [729000000000, -2070000000000]) (some
      (5, 7, 3)) (some (6, 7, 3)) (.next ([4725000000000], [5610000000000]) (some (6, 7, 3)) (some
      (6, 7, 3)) (.next ([600000000000], [750000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next
      ([492000000000, 4140000000000], [729000000000, -2070000000000]) (some (6, 7, 3)) (some (6, 7,
      3)) (.next ([3525000000000], [6210000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next
      ([3375000000000], [6210000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next ([2883000000000,
      -4140000000000], [5481000000000, 2070000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next
      ([1140000000000], [4035000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next ([1125000000000],
      [4800000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next ([540000000000], [3810000000000])
      (some (6, 7, 3)) (some (6, 7, 3)) (.next ([375000000000], [6150000000000]) (some (6, 7, 3))
      (some (6, 7, 3)) (.next ([300000000000], [5400000000000]) (some (6, 7, 3)) (some (6, 7, 3))
      fan8Owner0Part0))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness8Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000, 0], [1440000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 1, 2)) (.next ([4875000000000], [4140000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1815000000000], [2325000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([2700000000000, 9000000000000], [4500000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0], [2700000000000, 9000000000000]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-1440000000000, 9000000000000], [6315000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-4140000000000], [9015000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([-2325000000000], [4140000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-4500000000000, 9000000000000], [7200000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3))
      (.terminal (some (0, 1, 3)) (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness9Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1842000000000, 4140000000000], [129000000000,
      -2070000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([6300000000000], [450000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([1950000000000], [150000000000]) (some (5, 7, 3))
      (some (5, 7, 3)) (.next ([5925000000000], [825000000000]) (some (5, 7, 3)) (some (5, 7, 3))
      (.next ([5775000000000], [975000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next
      ([5700000000000], [1650000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([5550000000000],
      [1800000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([600000000000], [225000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([4329000000000, -2070000000000], [2292000000000,
      4140000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([5475000000000], [4275000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([600000000000], [600000000000]) (some (5, 7, 3))
      (some (5, 7, 3)) (.next ([642000000000, 4140000000000], [729000000000, -2070000000000]) (some
      (5, 7, 3)) (some (6, 7, 3)) (.next ([4725000000000], [5625000000000]) (some (6, 7, 3)) (some
      (6, 7, 3)) (.next ([600000000000], [750000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next
      ([492000000000, 4140000000000], [729000000000, -2070000000000]) (some (6, 7, 3)) (some (6, 7,
      3)) (.next ([3525000000000], [6225000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next
      ([3375000000000], [6225000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next ([2883000000000,
      -4140000000000], [5496000000000, 2070000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next
      ([1125000000000], [4050000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next ([1125000000000],
      [4800000000000]) (some (6, 7, 3)) (some (6, 7, 3)) (.next ([525000000000], [3825000000000])
      (some (6, 7, 3)) (some (6, 7, 3)) (.next ([375000000000], [6150000000000]) (some (6, 7, 3))
      (some (6, 7, 3)) (.next ([300000000000], [5400000000000]) (some (6, 7, 3)) (some (6, 7, 3))
      fan9Owner0Part0))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness9Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000, 0], [1425000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 1, 2)) (.next ([4875000000000], [4125000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1800000000000], [2325000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([2700000000000, 9000000000000], [4500000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0], [2700000000000, 9000000000000]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-1425000000000, 9000000000000], [6300000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-4125000000000], [9000000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([-2325000000000], [4125000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-4500000000000, 9000000000000], [7200000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3))
      (.terminal (some (0, 1, 3)) (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness10Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([2700000000000, 9000000000000], [825000000000,
      -9000000000000]) (some (2, 4, 1)) (some (4, 4, 1)) (.next ([6390000000000], [3525000000000])
      (some (4, 0, 1)) (some (4, 0, 1)) (.next ([3690000000000, -9000000000000], [2700000000000,
      9000000000000]) (some (4, 0, 1)) (some (4, 0, 1)) (.next ([2700000000000, 9000000000000],
      [2700000000000, 9000000000000]) (some (4, 0, 1)) (some (4, 1, 1)) (.next ([2700000000000,
      9000000000000], [3690000000000, -9000000000000]) (some (4, 1, 1)) (some (4, 1, 1)) (.next
      ([0], [2700000000000, 9000000000000]) (some (4, 1, 1)) (some (4, 1, 2)) (.next
      ([-825000000000, 9000000000000], [3525000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-3525000000000], [9915000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-2700000000000,
      -9000000000000], [6390000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-2700000000000,
      -9000000000000], [5400000000000, 18000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-3690000000000, 9000000000000], [6390000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness11Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([3675000000000], [2625000000000]) (some (2, 4,
      1)) (some (3, 4, 1)) (.next ([3690000000000, -9000000000000], [2700000000000, 9000000000000])
      (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2700000000000, 9000000000000], [2700000000000,
      9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2700000000000, 9000000000000],
      [3690000000000, -9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([975000000000,
      -9000000000000], [2625000000000]) (some (3, 4, 1)) (some (3, 4, 2)) (.next ([90000000000],
      [3675000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0], [2700000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2625000000000], [6300000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2700000000000, -9000000000000], [6390000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2700000000000, -9000000000000], [5400000000000,
      18000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3690000000000, 9000000000000],
      [6390000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2625000000000], [3600000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3675000000000], [3765000000000])
      (some (0, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1,
      2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness14Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1842000000000, 4140000000000], [129000000000,
      -2070000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([6300000000000], [450000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([1950000000000], [150000000000]) (some (5, 7, 3))
      (some (5, 7, 3)) (.next ([5925000000000], [825000000000]) (some (5, 7, 3)) (some (5, 7, 3))
      (.next ([4650000000000], [750000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next
      ([5775000000000], [975000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([2700000000000],
      [600000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([2700000000000], [750000000000])
      (some (5, 7, 3)) (some (5, 7, 3)) (.next ([5700000000000], [1650000000000]) (some (5, 7, 3))
      (some (5, 7, 3)) (.next ([5550000000000], [1800000000000]) (some (5, 7, 3)) (some (5, 7, 3))
      (.next ([600000000000], [225000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next
      ([3300000000000], [1350000000000]) (some (5, 7, 3)) (some (5, 7, 3)) (.next ([4329000000000,
      -2070000000000], [2292000000000, 4140000000000]) (some (5, 7, 3)) (some (7, 7, 3)) (.next
      ([5175000000000], [4275000000000]) (some (7, 7, 3)) (some (7, 7, 3)) (.next ([600000000000],
      [600000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next ([4950000000000], [5100000000000])
      (some (7, 2, 3)) (some (7, 2, 3)) (.next ([642000000000, 4140000000000], [729000000000,
      -2070000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next ([600000000000], [750000000000])
      (some (7, 2, 3)) (some (7, 2, 3)) (.next ([492000000000, 4140000000000], [729000000000,
      -2070000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next ([1125000000000], [4800000000000])
      (some (7, 2, 3)) (some (7, 2, 3)) (.next ([621000000000, 2070000000000], [2808000000000,
      -4140000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next ([375000000000], [6150000000000])
      (some (7, 2, 3)) (some (7, 2, 3)) (.next ([300000000000], [5400000000000]) (some (7, 2, 3))
      (some (7, 2, 3)) fan14Owner0Part0))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness14Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([6750000000000, 9000000000000], [2250000000000,
      -9000000000000]) (some (2, 4, 1)) (some (3, 4, 1)) (.next ([3690000000000, -9000000000000],
      [2700000000000, 9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2700000000000,
      9000000000000], [2700000000000, 9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next
      ([4050000000000], [4950000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2700000000000,
      9000000000000], [3690000000000, -9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next
      ([1440000000000], [2610000000000]) (some (3, 4, 1)) (some (3, 4, 2)) (.next ([1350000000000,
      -9000000000000], [4950000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0],
      [2700000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-2250000000000,
      9000000000000], [9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2700000000000,
      -9000000000000], [6390000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2700000000000,
      -9000000000000], [5400000000000, 18000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-4950000000000], [9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-3690000000000,
      9000000000000], [6390000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2610000000000],
      [4050000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4950000000000], [6300000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (4, 1,
      2)) (some (4, 1, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness14Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([4860000000000], [15000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([4950000000000, 0], [1350000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([4950000000000], [4050000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([2700000000000, 9000000000000], [4875000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([2685000000000, 9000000000000], [4875000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([75000000000], [8910000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([75000000000], [8925000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0, 0],
      [2700000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 4)) (.next ([-15000000000],
      [4875000000000]) (some (4, 1, 4)) (some (4, 2, 4)) (.next ([-1350000000000, 9000000000000],
      [6300000000000, -9000000000000]) (some (4, 2, 4)) (some (4, 2, 4)) (.next ([-4050000000000],
      [9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-4875000000000, 0],
      [7575000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-4875000000000, 0],
      [7560000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-8910000000000],
      [8985000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-8925000000000], [9000000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2,
      4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness15Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1842000000000, 4140000000000], [129000000000,
      -2070000000000]) (some (7, 1, 3)) (some (7, 1, 3)) (.next ([6300000000000], [450000000000])
      (some (7, 1, 3)) (some (7, 1, 3)) (.next ([1950000000000], [150000000000]) (some (7, 1, 3))
      (some (7, 1, 3)) (.next ([3375000000000], [450000000000]) (some (7, 1, 3)) (some (7, 1, 3))
      (.next ([5925000000000], [825000000000]) (some (7, 1, 3)) (some (7, 1, 3)) (.next
      ([3225000000000], [450000000000]) (some (7, 1, 3)) (some (7, 1, 3)) (.next ([5775000000000],
      [975000000000]) (some (7, 1, 3)) (some (7, 1, 3)) (.next ([5700000000000], [1650000000000])
      (some (7, 1, 3)) (some (7, 1, 3)) (.next ([3867000000000, 4140000000000], [1179000000000,
      -2070000000000]) (some (7, 1, 3)) (some (7, 1, 3)) (.next ([5550000000000], [1800000000000])
      (some (7, 1, 3)) (some (7, 1, 3)) (.next ([600000000000], [225000000000]) (some (7, 1, 3))
      (some (7, 2, 3)) (.next ([2025000000000], [1050000000000]) (some (7, 2, 3)) (some (7, 2, 3))
      (.next ([4329000000000, -2070000000000], [2292000000000, 4140000000000]) (some (7, 2, 3))
      (some (7, 2, 3)) (.next ([600000000000], [600000000000]) (some (7, 2, 3)) (some (7, 2, 3))
      (.next ([642000000000, 4140000000000], [729000000000, -2070000000000]) (some (7, 2, 3)) (some
      (7, 2, 3)) (.next ([600000000000], [750000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next
      ([492000000000, 4140000000000], [729000000000, -2070000000000]) (some (7, 2, 3)) (some (7, 2,
      3)) (.next ([1275000000000], [2400000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next
      ([2400000000000], [7200000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next ([1125000000000],
      [4800000000000]) (some (7, 2, 3)) (some (7, 2, 3)) (.next ([1575000000000], [7800000000000])
      (some (7, 2, 3)) (some (7, 2, 3)) (.next ([375000000000], [6150000000000]) (some (7, 2, 3))
      (some (7, 2, 7)) (.next ([300000000000], [5400000000000]) (some (7, 2, 7)) (some (7, 2, 7))
      fan15Owner0Part0))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness15Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4575000000000], [2625000000000]) (some (2, 0,
      4)) (some (3, 0, 4)) (.next ([3690000000000, -9000000000000], [2700000000000, 9000000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([2700000000000, 9000000000000], [2700000000000,
      9000000000000]) (some (3, 0, 4)) (some (3, 1, 4)) (.next ([2700000000000, 9000000000000],
      [3690000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([810000000000],
      [1815000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([1875000000000, -9000000000000],
      [5325000000000, 9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([75000000000,
      9000000000000], [4500000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([0], [2700000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-2625000000000], [7200000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2700000000000,
      -9000000000000], [6390000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2700000000000,
      -9000000000000], [5400000000000, 18000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3690000000000, 9000000000000], [6390000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-1815000000000], [2625000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-5325000000000,
      -9000000000000], [7200000000000]) (some (0, 1, 2)) (some (0, 4, 2)) (.next ([-4500000000000,
      9000000000000], [4575000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.terminal (some (0, 4, 2))
      (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Sext300000310000
