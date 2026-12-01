/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module


meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown2200002300003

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

theorem checkedPair24_3 :
    pairCheck (model24.B 3 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_4 :
    pairCheck (model24.B 4 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_5 :
    pairCheck (model24.B 5 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_6 :
    pairCheck (model24.B 6 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_8 :
    pairCheck (model24.B 8 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_9 :
    pairCheck (model24.B 9 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints24 (owner : Fin 10) :
    (model24.insert step24).B owner = model25.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair25_3 :
    pairCheck (model25.B 3 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_4 :
    pairCheck (model25.B 4 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_5 :
    pairCheck (model25.B 5 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_6 :
    pairCheck (model25.B 6 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_8 :
    pairCheck (model25.B 8 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_9 :
    pairCheck (model25.B 9 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints25 (owner : Fin 10) :
    (model25.insert step25).B owner = model26.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair26_0 :
    pairCheck (model26.B 0 ++ [step26.q]) 9000000000000 0 13 0 1 100 12 = true := by
  rfl

theorem checkedPair26_1 :
    pairCheck (model26.B 1 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_2 :
    pairCheck (model26.B 2 ++ [step26.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair26_3 :
    pairCheck (model26.B 3 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_4 :
    pairCheck (model26.B 4 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_7 :
    pairCheck (model26.B 7 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_8 :
    pairCheck (model26.B 8 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints26 (owner : Fin 10) :
    (model26.insert step26).B owner = model27.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair27_2 :
    pairCheck (model27.B 2 ++ [step27.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair27_3 :
    pairCheck (model27.B 3 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_4 :
    pairCheck (model27.B 4 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_5 :
    pairCheck (model27.B 5 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_7 :
    pairCheck (model27.B 7 ++ [step27.q]) 9000000000000 1 4 0 1 100 12 = true := by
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

theorem checkedPair28_2 :
    pairCheck (model28.B 2 ++ [step28.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair28_3 :
    pairCheck (model28.B 3 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_4 :
    pairCheck (model28.B 4 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_5 :
    pairCheck (model28.B 5 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_7 :
    pairCheck (model28.B 7 ++ [step28.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_8 :
    pairCheck (model28.B 8 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_9 :
    pairCheck (model28.B 9 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints28 (owner : Fin 10) :
    (model28.insert step28).B owner = model29.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair29_4 :
    pairCheck (model29.B 4 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_5 :
    pairCheck (model29.B 5 ++ [step29.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair29_6 :
    pairCheck (model29.B 6 ++ [step29.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair29_7 :
    pairCheck (model29.B 7 ++ [step29.q]) 9000000000000 2 4 0 1 100 12 = true := by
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
    pairCheck (model30.B 0 ++ [step30.q]) 9000000000000 9 11 0 1 100 12 = true := by
  rfl

theorem checkedPair30_1 :
    pairCheck (model30.B 1 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_2 :
    pairCheck (model30.B 2 ++ [step30.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair30_3 :
    pairCheck (model30.B 3 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_6 :
    pairCheck (model30.B 6 ++ [step30.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_7 :
    pairCheck (model30.B 7 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_8 :
    pairCheck (model30.B 8 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_9 :
    pairCheck (model30.B 9 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints30 (owner : Fin 10) :
    (model30.insert step30).B owner = model31.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair31_3 :
    pairCheck (model31.B 3 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_4 :
    pairCheck (model31.B 4 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_5 :
    pairCheck (model31.B 5 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_6 :
    pairCheck (model31.B 6 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
@[expose] def orientationWitness24Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5295000000000], [201000000000]) (some (13, 3,
      13)) (some (13, 3, 13)) (.next ([1539000000000], [81000000000]) (some (13, 3, 13)) (some (13,
      3, 13)) (.next ([6360000000000], [600000000000]) (some (13, 3, 13)) (some (13, 3, 13)) (.next
      ([1539000000000], [162000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([6981000000000],
      [810000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([5070000000000], [660000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([7215000000000], [1035000000000]) (some (9, 3,
      13)) (some (9, 3, 13)) (.next ([7395000000000], [1230000000000]) (some (9, 3, 13)) (some (9,
      3, 13)) (.next ([1035000000000], [195000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([1950000000000], [375000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([7440000000000],
      [1431000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([4875000000000], [1035000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([4755000000000], [1200000000000]) (some (9, 3,
      13)) (some (9, 3, 13)) (.next ([7215000000000], [1890000000000]) (some (9, 3, 13)) (some (9,
      3, 13)) (.next ([1080000000000], [315000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([1830000000000], [540000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([7020000000000],
      [2265000000000]) (some (9, 3, 13)) (some (9, 3, 13)) fan24Owner0Part4))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness24Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1125000000000, 0], [195000000000,
      9000000000000]) none none (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) none none (.next ([2640000000000], [2865000000000]) none none (.next
      ([1980000000000, 9000000000000], [2775000000000, -9000000000000]) none none (.next
      ([855000000000, 9000000000000], [1785000000000]) none none (.next ([1230000000000,
      9000000000000], [2640000000000]) none none (.next ([375000000000], [855000000000]) none none
      (.next ([1785000000000], [4095000000000]) none none (.next ([0], [6735000000000,
      9000000000000]) none none (.next ([-195000000000, -9000000000000], [1320000000000,
      9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-1980000000000, -9000000000000],
      [3960000000000, 18000000000000]) (some (4, 2, 3)) none (.next ([-2865000000000],
      [5505000000000]) none none (.next ([-2775000000000, 9000000000000], [4755000000000, 0]) none
      none (.next ([-1785000000000], [2640000000000, 9000000000000]) none none (.next
      ([-2640000000000], [3870000000000, 9000000000000]) none none (.next ([-855000000000],
      [1230000000000]) none none (.next ([-4095000000000], [5880000000000]) none none (.terminal
      none none none)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness24Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([660000000000, -9000000000000], [90000000000,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2640000000000], [4140000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1980000000000, 9000000000000], [4050000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2640000000000], [7110000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1980000000000, 9000000000000], [7020000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([660000000000, -9000000000000],
      [7110000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0], [7020000000000,
      -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([-90000000000, -9000000000000],
      [750000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-4140000000000],
      [6780000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4050000000000, 9000000000000],
      [6030000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-7110000000000],
      [9750000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-7020000000000, 9000000000000],
      [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-7110000000000, 0],
      [7770000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5295000000000], [201000000000]) (some (13, 3,
      13)) (some (13, 3, 13)) (.next ([1539000000000], [81000000000]) (some (13, 3, 13)) (some (13,
      3, 13)) (.next ([6645000000000], [690000000000]) (some (13, 3, 13)) (some (13, 3, 13)) (.next
      ([1539000000000], [162000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([7266000000000],
      [900000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([5070000000000], [660000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([7500000000000], [1125000000000]) (some (9, 3,
      13)) (some (9, 3, 13)) (.next ([7680000000000], [1320000000000]) (some (9, 3, 13)) (some (9,
      3, 13)) (.next ([1035000000000], [195000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([1950000000000], [375000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([7725000000000],
      [1521000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([4875000000000], [1035000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([4755000000000], [1200000000000]) (some (9, 3,
      13)) (some (9, 3, 13)) (.next ([7500000000000], [1980000000000]) (some (9, 3, 13)) (some (9,
      3, 13)) (.next ([1080000000000], [315000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([1830000000000], [540000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([7305000000000],
      [2355000000000]) (some (9, 3, 13)) (some (9, 3, 13)) fan25Owner0Part4))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([750000000000], [570000000000]) none none (.next
      ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) none none (.next
      ([2355000000000], [2775000000000]) none none (.next ([1980000000000, 9000000000000],
      [2775000000000, -9000000000000]) none none (.next ([1605000000000, 9000000000000],
      [2355000000000]) none none (.next ([855000000000, 9000000000000], [1785000000000]) none none
      (.next ([1785000000000], [4095000000000]) none none (.next ([0], [6735000000000,
      9000000000000]) none none (.next ([0, -9000000000000], [375000000000, 0]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-570000000000], [1320000000000]) (some (4, 2, 3)) none (.next
      ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) none none (.next
      ([-2775000000000], [5130000000000]) none none (.next ([-2775000000000, 9000000000000],
      [4755000000000, 0]) none none (.next ([-2355000000000], [3960000000000, 9000000000000]) none
      none (.next ([-1785000000000], [2640000000000, 9000000000000]) none none (.next
      ([-4095000000000], [5880000000000]) none none (.terminal none none none)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2355000000000], [4050000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1980000000000, 9000000000000], [4050000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2355000000000], [7020000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1980000000000, 9000000000000], [7020000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([375000000000, -9000000000000],
      [7020000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0], [7020000000000,
      -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([0, -9000000000000], [375000000000,
      0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-4050000000000], [6405000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([-4050000000000, 9000000000000], [6030000000000, 0]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([-7020000000000], [9375000000000]) (some (4, 0, 2)) (some (4, 1,
      2)) (.next ([-7020000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([-7020000000000, 0], [7395000000000, -9000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness26Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([1740000000000, 0], [240000000000,
      9000000000000]) (some (0, 0, 4)) (some (0, 1, 4)) (.next ([4620000000000], [3510000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([4860000000000, 9000000000000],
      [5250000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2880000000000, 0],
      [3270000000000, -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2880000000000],
      [5250000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([240000000000, 9000000000000],
      [1740000000000, 0]) (some (0, 1, 4)) (some (0, 4, 4)) (.next ([0, 0], [1980000000000,
      9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-240000000000, -9000000000000],
      [1980000000000, 9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-3510000000000],
      [8130000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-1980000000000, -9000000000000],
      [3960000000000, 18000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-5250000000000,
      0], [10110000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-3270000000000, 9000000000000], [6150000000000, -9000000000000]) (some (0, 4, 3)) (some (0,
      4, 3)) (.next ([-5250000000000], [8130000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-1740000000000, 0], [1980000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.terminal (some (0, 4, 0)) (some (0, 4, 0)) (some (0, 4, 0)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness26Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([1770000000000, -9000000000000], [1110000000000,
      9000000000000]) (some (2, 3, 1)) (some (2, 3, 2)) (.next ([1980000000000, 9000000000000],
      [5610000000000]) (some (2, 3, 2)) (some (2, 3, 2)) (.next ([870000000000], [2880000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([870000000000], [8490000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([0, 0], [1980000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3,
      2)) (.next ([-1110000000000, -9000000000000], [2880000000000]) (some (0, 3, 2)) (some (0, 3,
      2)) (.next ([-5610000000000, 0], [7590000000000, 9000000000000]) (some (0, 3, 2)) (some (3, 3,
      2)) (.next ([-2880000000000], [3750000000000]) (some (3, 3, 2)) (some (3, 3, 2)) (.next
      ([-8490000000000], [9360000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 2)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5295000000000], [201000000000]) (some (9, 3,
      13)) (some (9, 3, 13)) (.next ([1539000000000], [81000000000]) (some (9, 3, 13)) (some (9, 3,
      13)) (.next ([1539000000000], [162000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([5070000000000], [660000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1035000000000],
      [195000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1950000000000], [375000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([3630000000000], [750000000000]) (some (9, 3, 13))
      (some (9, 3, 13)) (.next ([4875000000000], [1035000000000]) (some (9, 3, 13)) (some (9, 3,
      13)) (.next ([4755000000000], [1200000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([1080000000000], [315000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1830000000000],
      [540000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([621000000000], [210000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1749000000000], [621000000000]) (some (9, 3, 13))
      (some (10, 3, 13)) (.next ([4215000000000], [1515000000000]) (some (10, 3, 13)) (some (10, 3,
      13)) (.next ([1080000000000], [396000000000]) (some (10, 3, 13)) (some (10, 3, 13)) (.next
      ([480000000000], [180000000000]) (some (10, 3, 13)) (some (10, 3, 13)) (.next
      ([3840000000000], [1695000000000]) (some (10, 3, 13)) (some (10, 3, 13))
      fan27Owner0Part4))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1125000000000, 0], [195000000000,
      9000000000000]) none none (.next ([3375000000000, 0], [1575000000000, 9000000000000]) none
      none (.next ([2250000000000], [1380000000000]) (some (3, 4, 3)) (some (3, 4, 3)) (.next
      ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) (some (3, 4, 3)) (some (3, 4,
      3)) (.next ([1980000000000, 9000000000000], [2775000000000, -9000000000000]) (some (3, 4, 3))
      (some (3, 4, 3)) (.next ([855000000000, 9000000000000], [1785000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([1785000000000], [4095000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([405000000000], [7725000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([0],
      [6735000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-195000000000,
      -9000000000000], [1320000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-1575000000000, -9000000000000], [4950000000000, 9000000000000]) (some (0, 4, 3)) (some (1,
      4, 3)) (.next ([-1380000000000], [3630000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (1, 4, 3)) (some (4,
      4, 3)) (.next ([-2775000000000, 9000000000000], [4755000000000, 0]) (some (4, 4, 3)) (some (4,
      4, 3)) (.next ([-1785000000000], [2640000000000, 9000000000000]) (some (4, 4, 3)) none (.next
      ([-4095000000000], [5880000000000]) none none (.next ([-7725000000000], [8130000000000]) none
      none (.terminal none none none)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness28Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5295000000000], [201000000000]) (some (9, 3,
      13)) (some (9, 3, 13)) (.next ([1539000000000], [81000000000]) (some (9, 3, 13)) (some (9, 3,
      13)) (.next ([1539000000000], [162000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([5070000000000], [660000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1035000000000],
      [195000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1950000000000], [375000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([4875000000000], [1035000000000]) (some (9, 3,
      13)) (some (9, 3, 13)) (.next ([4755000000000], [1200000000000]) (some (9, 3, 13)) (some (9,
      3, 13)) (.next ([3750000000000], [1035000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next
      ([1080000000000], [315000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1830000000000],
      [540000000000]) (some (9, 3, 13)) (some (9, 3, 13)) (.next ([621000000000], [210000000000])
      (some (9, 3, 13)) (some (9, 3, 13)) (.next ([1749000000000], [621000000000]) (some (9, 3, 13))
      (some (10, 3, 13)) (.next ([4215000000000], [1515000000000]) (some (10, 3, 13)) (some (10, 3,
      13)) (.next ([1080000000000], [396000000000]) (some (10, 3, 13)) (some (10, 3, 13)) (.next
      ([480000000000], [180000000000]) (some (10, 3, 13)) (some (10, 3, 13)) (.next
      ([3840000000000], [1695000000000]) (some (10, 3, 13)) (some (10, 3, 13))
      fan28Owner0Part4))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness28Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1125000000000, 0], [195000000000,
      9000000000000]) none none (.next ([3090000000000, 0], [1980000000000, 9000000000000]) none
      none (.next ([1965000000000], [1785000000000]) none none (.next ([1980000000000,
      9000000000000], [1980000000000, 9000000000000]) (some (3, 4, 3)) (some (3, 4, 3)) (.next
      ([1980000000000, 9000000000000], [2775000000000, -9000000000000]) (some (3, 4, 3)) (some (3,
      4, 3)) (.next ([855000000000, 9000000000000], [1785000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([1785000000000], [4095000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([0],
      [6735000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-195000000000,
      -9000000000000], [1320000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-1980000000000, -9000000000000], [5070000000000, 9000000000000]) (some (0, 4, 3)) (some (1,
      4, 3)) (.next ([-1785000000000], [3750000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (1, 4, 3)) (some (4,
      4, 3)) (.next ([-2775000000000, 9000000000000], [4755000000000, 0]) (some (4, 4, 3)) (some (4,
      4, 3)) (.next ([-1785000000000], [2640000000000, 9000000000000]) (some (4, 4, 3)) none (.next
      ([-4095000000000], [5880000000000]) none none (.terminal none none none)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([7605000000000, 9000000000000], [1080000000000,
      -9000000000000]) none none (.next ([1125000000000, 0], [195000000000, 9000000000000]) (some
      (4, 2, 3)) (some (4, 2, 3)) (.next ([4965000000000], [1935000000000]) (some (4, 2, 3)) (some
      (4, 2, 3)) (.next ([3645000000000, -9000000000000], [3060000000000, 0]) (some (4, 2, 3)) (some
      (4, 2, 3)) (.next ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) (some (4,
      2, 3)) (some (4, 2, 3)) (.next ([1980000000000, 9000000000000], [2775000000000,
      -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([855000000000, 9000000000000],
      [1785000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([1785000000000], [4095000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([870000000000], [7815000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([0], [6735000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-1080000000000, 9000000000000], [8685000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-195000000000, -9000000000000], [1320000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-1935000000000], [6900000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-3060000000000, 0], [6705000000000, -9000000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-2775000000000, 9000000000000], [4755000000000, 0]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-1785000000000], [2640000000000, 9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-4095000000000], [5880000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-7815000000000], [8685000000000]) (some (4, 2, 3)) none (.terminal none none
      none)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([660000000000, -9000000000000],
      [90000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([285000000000],
      [90000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([5385000000000, 0], [1980000000000,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([3735000000000], [2310000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([3645000000000], [2685000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([3645000000000, -9000000000000], [3060000000000, 0]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([750000000000], [975000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([2010000000000], [3060000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      fan29Owner2Part0))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([3000000000000], [900000000000, 9000000000000])
      (some (2, 0, 4)) (some (3, 0, 4)) (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([3375000000000, 0], [3960000000000,
      -9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([2295000000000], [4020000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([3375000000000], [5940000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([1080000000000], [1920000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([1395000000000, -9000000000000], [7920000000000, 9000000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([60000000000, 9000000000000], [1020000000000, -9000000000000]) (some
      (3, 0, 4)) (some (3, 4, 4)) (.next ([0], [1980000000000, 9000000000000]) (some (3, 4, 4))
      (some (3, 4, 4)) (.next ([-900000000000, -9000000000000], [3900000000000, 9000000000000])
      (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-1980000000000, -9000000000000], [3960000000000,
      18000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-3960000000000, 9000000000000],
      [7335000000000, -9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-4020000000000],
      [6315000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5940000000000], [9315000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1920000000000], [3000000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-7920000000000, -9000000000000], [9315000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-1020000000000, 9000000000000], [1080000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness30Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([6930000000000, 9000000000000], [2520000000000,
      -9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([4950000000000], [4500000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2970000000000, -9000000000000],
      [4500000000000, 0]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0], [1980000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 3, 3)) (.next ([-2520000000000, 9000000000000],
      [9450000000000]) (some (0, 3, 3)) (some (0, 3, 3)) (.next ([-4500000000000], [9450000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-1980000000000, -9000000000000], [3960000000000,
      18000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-4500000000000, 0],
      [7470000000000, -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some (0, 3, 2))
      (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness31Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([5730000000000, 9000000000000], [390000000000,
      -9000000000000]) none none (.next ([6120000000000], [1005000000000]) none none (.next
      ([1125000000000, 0], [195000000000, 9000000000000]) none none (.next ([3090000000000],
      [1245000000000]) none none (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) none none (.next ([1980000000000, 9000000000000], [2775000000000,
      -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([855000000000, 9000000000000],
      [1785000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([1785000000000], [4095000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([0], [6735000000000, 9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-390000000000, 9000000000000], [6120000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-1005000000000], [7125000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-195000000000, -9000000000000], [1320000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-1245000000000], [4335000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-2775000000000, 9000000000000], [4755000000000, 0]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-1785000000000], [2640000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-4095000000000], [5880000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.terminal (some (4, 2, 3)) none none)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness31Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([660000000000, -9000000000000],
      [90000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([285000000000],
      [90000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([5385000000000, 0], [1980000000000,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([3225000000000], [2025000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([1860000000000], [1620000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([1770000000000], [1995000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([750000000000], [975000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([1770000000000, -9000000000000], [2370000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2))
      fan31Owner2Part0))))))))))

end ConwaySoifer.Simplified.Certificates.Aown220000230000
