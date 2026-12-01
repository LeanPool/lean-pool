/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module


meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700003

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

theorem checkedPair24_0 :
    pairCheck (model24.B 0 ++ [step24.q]) 9000000000000 5 11 0 1 100 12 = true := by
  rfl

theorem checkedPair24_1 :
    pairCheck (model24.B 1 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_2 :
    pairCheck (model24.B 2 ++ [step24.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair24_3 :
    pairCheck (model24.B 3 ++ [step24.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_5 :
    pairCheck (model24.B 5 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_6 :
    pairCheck (model24.B 6 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_7 :
    pairCheck (model24.B 7 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_9 :
    pairCheck (model24.B 9 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints24 (owner : Fin 10) :
    (model24.insert step24).B owner = model25.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair25_0 :
    pairCheck (model25.B 0 ++ [step25.q]) 9000000000000 5 11 0 1 100 12 = true := by
  rfl

theorem checkedPair25_1 :
    pairCheck (model25.B 1 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_2 :
    pairCheck (model25.B 2 ++ [step25.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair25_3 :
    pairCheck (model25.B 3 ++ [step25.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_6 :
    pairCheck (model25.B 6 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_7 :
    pairCheck (model25.B 7 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_8 :
    pairCheck (model25.B 8 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_9 :
    pairCheck (model25.B 9 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints25 (owner : Fin 10) :
    (model25.insert step25).B owner = model26.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair26_1 :
    pairCheck (model26.B 1 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_4 :
    pairCheck (model26.B 4 ++ [step26.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair26_5 :
    pairCheck (model26.B 5 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_6 :
    pairCheck (model26.B 6 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_7 :
    pairCheck (model26.B 7 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_8 :
    pairCheck (model26.B 8 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_9 :
    pairCheck (model26.B 9 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints26 (owner : Fin 10) :
    (model26.insert step26).B owner = model27.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair27_1 :
    pairCheck (model27.B 1 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_5 :
    pairCheck (model27.B 5 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_6 :
    pairCheck (model27.B 6 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_7 :
    pairCheck (model27.B 7 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_8 :
    pairCheck (model27.B 8 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_9 :
    pairCheck (model27.B 9 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints27 (owner : Fin 10) :
    (model27.insert step27).B owner = model28.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair28_0 :
    pairCheck (model28.B 0 ++ [step28.q]) 9000000000000 5 11 0 1 100 12 = true := by
  rfl

theorem checkedPair28_1 :
    pairCheck (model28.B 1 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_2 :
    pairCheck (model28.B 2 ++ [step28.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair28_3 :
    pairCheck (model28.B 3 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_4 :
    pairCheck (model28.B 4 ++ [step28.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair28_6 :
    pairCheck (model28.B 6 ++ [step28.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_7 :
    pairCheck (model28.B 7 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_8 :
    pairCheck (model28.B 8 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_9 :
    pairCheck (model28.B 9 ++ [step28.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints28 (owner : Fin 10) :
    (model28.insert step28).B owner = model29.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair29_4 :
    pairCheck (model29.B 4 ++ [step29.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair29_5 :
    pairCheck (model29.B 5 ++ [step29.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair29_6 :
    pairCheck (model29.B 6 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_7 :
    pairCheck (model29.B 7 ++ [step29.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair29_8 :
    pairCheck (model29.B 8 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_9 :
    pairCheck (model29.B 9 ++ [step29.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints29 (owner : Fin 10) :
    (model29.insert step29).B owner = model30.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair30_0 :
    pairCheck (model30.B 0 ++ [step30.q]) 9000000000000 5 8 0 1 100 12 = true := by
  rfl

theorem checkedPair30_1 :
    pairCheck (model30.B 1 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_2 :
    pairCheck (model30.B 2 ++ [step30.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair30_3 :
    pairCheck (model30.B 3 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_4 :
    pairCheck (model30.B 4 ++ [step30.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair30_6 :
    pairCheck (model30.B 6 ++ [step30.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_7 :
    pairCheck (model30.B 7 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_8 :
    pairCheck (model30.B 8 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints30 (owner : Fin 10) :
    (model30.insert step30).B owner = model31.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair31_3 :
    pairCheck (model31.B 3 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_4 :
    pairCheck (model31.B 4 ++ [step31.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair31_5 :
    pairCheck (model31.B 5 ++ [step31.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair31_6 :
    pairCheck (model31.B 6 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_7 :
    pairCheck (model31.B 7 ++ [step31.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_8 :
    pairCheck (model31.B 8 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_9 :
    pairCheck (model31.B 9 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints31 (owner : Fin 10) :
    (model31.insert step31).B owner = model32.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness24Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([4740000000000, -9000000000000], [1440000000000,
      9000000000000]) (some (0, 0, 3)) (some (0, 1, 3)) (.next ([5175000000000], [4785000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([3735000000000, -9000000000000], [4785000000000, 0])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([1395000000000], [3780000000000]) (some (0, 1, 3))
      (some (0, 3, 3)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3,
      2)) (.next ([-1440000000000, -9000000000000], [6180000000000, 0]) (some (0, 3, 2)) (some (0,
      3, 2)) (.next ([-4785000000000], [9960000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-4785000000000, 0], [8520000000000, -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-3780000000000], [5175000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([5730000000000, 0], [2310000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([1170000000000], [750000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([5730000000000], [3750000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) (some
      (4, 1, 2)) (some (4, 1, 3)) (.next ([4290000000000, -9000000000000], [5190000000000,
      9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([3810000000000], [4920000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.next ([690000000000, 9000000000000], [1920000000000, 0])
      (some (4, 1, 3)) (some (4, 1, 4)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (4, 1,
      4)) (some (4, 1, 4)) (.next ([-2310000000000, 9000000000000], [8040000000000, -9000000000000])
      (some (4, 1, 4)) (some (4, 2, 4)) (.next ([-750000000000], [1920000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-3750000000000], [9480000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-1440000000000, -9000000000000], [2880000000000, 18000000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-5190000000000, -9000000000000], [9480000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-4920000000000], [8730000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-1920000000000, 0], [2610000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness26Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4320000000000], [60000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([2592000000000], [93000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([7050000000000], [360000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([8640000000000], [555000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([7560000000000],
      [555000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6788400000000, 2490000000000],
      [758400000000, 2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5970000000000],
      [780000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6390000000000], [1020000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6106800000000, 4980000000000], [1041600000000,
      -2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5991600000000, -2490000000000],
      [1156800000000, 4980000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5116800000000,
      4980000000000], [1101600000000, -2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([1838400000000, 2490000000000], [398400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5970000000000], [1440000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([3252000000000], [873000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6593400000000,
      2490000000000], [2008200000000, -4980000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6855000000000], [2145000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5708400000000,
      2490000000000], [1838400000000, 2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6991800000000, 4980000000000], [2406600000000, -2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([6195000000000], [2145000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5310000000000], [2100000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([4718400000000,
      2490000000000], [1898400000000, 2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6855000000000], [2805000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([4911600000000,
      -2490000000000], [2236800000000, 4980000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan26Owner0Part2))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4320000000000], [60000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([2592000000000], [93000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([7050000000000], [360000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6788400000000, 2490000000000], [758400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5970000000000], [780000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6390000000000], [1020000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6106800000000,
      4980000000000], [1041600000000, -2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5991600000000, -2490000000000], [1156800000000, 4980000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5116800000000, 4980000000000], [1101600000000, -2490000000000]) (some (11, 2,
      5)) (some (11, 2, 5)) (.next ([1838400000000, 2490000000000], [398400000000, 2490000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5970000000000], [1440000000000]) (some (11, 2,
      5)) (some (11, 2, 5)) (.next ([3252000000000], [873000000000]) (some (11, 2, 5)) (some (11, 2,
      5)) (.next ([4980000000000], [1500000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5708400000000, 2490000000000], [1838400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5310000000000], [2100000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([4718400000000, 2490000000000], [1898400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([4911600000000, -2490000000000], [2236800000000, 4980000000000]) (some (11, 2,
      5)) (some (11, 2, 5)) (.next ([1530000000000], [720000000000]) (some (11, 2, 5)) (some (11, 2,
      5)) (.next ([3252000000000], [1533000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([4320000000000], [2160000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([3921600000000,
      -2490000000000], [2296800000000, 4980000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan27Owner0Part2))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([8040000000000], [240000000000]) (some (0, 5, 1))
      (some (0, 5, 2)) (.next ([7605000000000, 0], [960000000000, 9000000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([7560000000000, 0], [1005000000000, 9000000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([7560000000000, -9000000000000], [1440000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([5790000000000, 0], [1440000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) fan27Owner2Part0))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([5250000000000], [480000000000]) (some (3, 0, 5))
      (some (3, 1, 5)) (.next ([4785000000000, 0], [480000000000, 9000000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) (.next ([6750000000000], [1530000000000, -9000000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) fan27Owner4Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([7065000000000, 9000000000000], [1440000000000,
      -9000000000000]) none none (.next ([4185000000000, -9000000000000], [2880000000000, 0]) none
      none (.next ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1440000000000, 9000000000000], [3240000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([945000000000], [7560000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([0], [6120000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([-1440000000000, 9000000000000], [8505000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([-2880000000000, 0], [7065000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-1440000000000, -9000000000000], [2880000000000, 18000000000000]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-3240000000000, 9000000000000], [4680000000000, 0]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-7560000000000], [8505000000000]) (some (3, 1, 2)) none
      (.terminal none none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([435000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) (.next ([435000000000, -9000000000000],
      [45000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4230000000000],
      [2400000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4185000000000], [2445000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([4185000000000, -9000000000000], [2880000000000, 0])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([2415000000000], [2880000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([1440000000000, -9000000000000], [1935000000000, 9000000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([480000000000], [1335000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([435000000000], [1335000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([480000000000], [7125000000000]) (some (0, 1, 2)) (some (0, 1, 3)) (.next
      ([435000000000], [7125000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [1440000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, -9000000000000],
      [435000000000, 0]) (some (0, 1, 3)) (some (0, 1, 4)) (.next ([-45000000000, -9000000000000],
      [480000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2400000000000],
      [6630000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2445000000000], [6630000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2880000000000, 0], [7065000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2880000000000], [5295000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1935000000000, -9000000000000], [3375000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1335000000000], [1815000000000]) (some (0, 1, 4))
      (some (5, 1, 4)) (.next ([-1335000000000], [1770000000000]) (some (5, 1, 4)) (some (5, 1, 4))
      (.next ([-7125000000000], [7605000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
      ([-7125000000000], [7560000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.terminal (some (5, 1,
      4)) (some (5, 1, 0)) (some (5, 1, 4)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([5475000000000], [555000000000]) (some (2, 0, 4))
      (some (3, 0, 4)) (.next ([6030000000000], [720000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([6195000000000], [1440000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([4590000000000, -9000000000000], [2160000000000, 9000000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([2745000000000], [2655000000000]) (some (3, 0, 4)) (some (3, 1, 4))
      (.next ([3375000000000], [6120000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([1935000000000, -9000000000000], [7560000000000, 9000000000000]) (some (3, 1, 4)) (some (3,
      1, 4)) (.next ([75000000000], [3300000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [1440000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-555000000000],
      [6030000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-720000000000], [6750000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1440000000000, -9000000000000], [7635000000000,
      9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2160000000000, -9000000000000],
      [6750000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2655000000000], [5400000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6120000000000], [9495000000000]) (some (0, 1, 2))
      (some (0, 4, 2)) (.next ([-7560000000000, -9000000000000], [9495000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-3300000000000], [3375000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness30Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([6480000000000], [375000000000]) (some (4, 0, 1))
      (some (4, 1, 2)) (.next ([2625000000000], [615000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([1185000000000, -9000000000000], [615000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([825000000000, 9000000000000], [1800000000000, -9000000000000]) (some (4, 1, 2)) (some
      (4, 1, 3)) (.next ([2250000000000, 0], [6030000000000, -9000000000000]) (some (4, 1, 3)) (some
      (4, 1, 3)) (.next ([2250000000000], [7470000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([810000000000, -9000000000000], [7470000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([0, 0], [1440000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-375000000000], [6855000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-615000000000],
      [3240000000000]) (some (4, 1, 3)) (some (4, 1, 4)) (.next ([-615000000000], [1800000000000,
      -9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-1800000000000, 9000000000000],
      [2625000000000, 0]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-6030000000000, 9000000000000],
      [8280000000000, -9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-7470000000000],
      [9720000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-7470000000000], [8280000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1, 4)) (some (0, 1,
      4)) (some (0, 1, 4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness31Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([5565000000000, 9000000000000], [480000000000,
      -9000000000000]) none none (.next ([6045000000000], [555000000000]) none none (.next
      ([2685000000000, -9000000000000], [1920000000000, 0]) none none (.next ([1440000000000,
      9000000000000], [1440000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([1440000000000, 9000000000000], [3240000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([0], [6120000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-480000000000, 9000000000000], [6045000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-555000000000], [6600000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1920000000000,
      0], [4605000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-1440000000000, -9000000000000], [2880000000000, 18000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-3240000000000, 9000000000000], [4680000000000, 0]) (some (3, 1, 2)) (some (3,
      1, 2)) (.terminal (some (3, 1, 2)) none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness31Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([435000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) fan31Owner2Part0))


/-- Exact witnesses for the two subintervals of this exclusion. -/
@[expose] def splitWitness26Owner2 : ExclusionHint :=
    (.split (0) (53) (142) (14200) (.witnessedFan (.next ([435000000000,
      -9000000000000], [0, 9000000000000]) (some (0, 5, 1)) (some (5, 5, 2)) (.next ([7605000000000,
      0], [960000000000, 9000000000000]) (some (5, 5, 2)) (some (5, 5, 2)) (.next ([7560000000000,
      0], [1005000000000, 9000000000000]) (some (5, 5, 2)) (some (5, 5, 2)) fan26Owner2Part0))))
      (.witnessedFan (.next ([7605000000000, 0], [960000000000, 9000000000000]) (some (0, 5, 1))
      (some (5, 5, 2)) fan26Owner2Part1)))

/-- Verify the two closed checks before composing the interval split. -/
theorem checkedSplit26_2 :
    ExclusionHint.check (model26.B 2 ++ [step26.q]) 9000000000000
      (model26.caps 2) (model26.ord 2) 12 splitWitness26Owner2 0 1 100 = true := by
  delta splitWitness26Owner2
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end ConwaySoifer.Simplified.Certificates.Aown160000170000
