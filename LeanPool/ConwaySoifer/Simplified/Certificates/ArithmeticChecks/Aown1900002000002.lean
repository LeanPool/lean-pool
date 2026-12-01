/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown190000200000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1900002000002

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

namespace ConwaySoifer.Simplified.Certificates.Aown190000200000

open ConwaySoifer.Certificates

theorem checkedPair16_3 :
    pairCheck (model16.B 3 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_4 :
    pairCheck (model16.B 4 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_5 :
    pairCheck (model16.B 5 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_6 :
    pairCheck (model16.B 6 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_7 :
    pairCheck (model16.B 7 ++ [step16.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair16_8 :
    pairCheck (model16.B 8 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_9 :
    pairCheck (model16.B 9 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints16 (owner : Fin 10) :
    (model16.insert step16).B owner = model17.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair17_3 :
    pairCheck (model17.B 3 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_4 :
    pairCheck (model17.B 4 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_5 :
    pairCheck (model17.B 5 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_6 :
    pairCheck (model17.B 6 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_7 :
    pairCheck (model17.B 7 ++ [step17.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair17_8 :
    pairCheck (model17.B 8 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_9 :
    pairCheck (model17.B 9 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints17 (owner : Fin 10) :
    (model17.insert step17).B owner = model18.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair18_3 :
    pairCheck (model18.B 3 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_4 :
    pairCheck (model18.B 4 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_5 :
    pairCheck (model18.B 5 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_7 :
    pairCheck (model18.B 7 ++ [step18.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair18_8 :
    pairCheck (model18.B 8 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_9 :
    pairCheck (model18.B 9 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints18 (owner : Fin 10) :
    (model18.insert step18).B owner = model19.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair19_3 :
    pairCheck (model19.B 3 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_4 :
    pairCheck (model19.B 4 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_5 :
    pairCheck (model19.B 5 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_6 :
    pairCheck (model19.B 6 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_8 :
    pairCheck (model19.B 8 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_9 :
    pairCheck (model19.B 9 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints19 (owner : Fin 10) :
    (model19.insert step19).B owner = model20.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair20_3 :
    pairCheck (model20.B 3 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_4 :
    pairCheck (model20.B 4 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_5 :
    pairCheck (model20.B 5 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_6 :
    pairCheck (model20.B 6 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_8 :
    pairCheck (model20.B 8 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_9 :
    pairCheck (model20.B 9 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints20 (owner : Fin 10) :
    (model20.insert step20).B owner = model21.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair21_0 :
    pairCheck (model21.B 0 ++ [step21.q]) 9000000000000 0 12 0 1 100 12 = true := by
  rfl

theorem checkedPair21_1 :
    pairCheck (model21.B 1 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_2 :
    pairCheck (model21.B 2 ++ [step21.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_4 :
    pairCheck (model21.B 4 ++ [step21.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_5 :
    pairCheck (model21.B 5 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_6 :
    pairCheck (model21.B 6 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_7 :
    pairCheck (model21.B 7 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_9 :
    pairCheck (model21.B 9 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints21 (owner : Fin 10) :
    (model21.insert step21).B owner = model22.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair22_1 :
    pairCheck (model22.B 1 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_4 :
    pairCheck (model22.B 4 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_5 :
    pairCheck (model22.B 5 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_6 :
    pairCheck (model22.B 6 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_7 :
    pairCheck (model22.B 7 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_8 :
    pairCheck (model22.B 8 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_9 :
    pairCheck (model22.B 9 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints22 (owner : Fin 10) :
    (model22.insert step22).B owner = model23.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair23_1 :
    pairCheck (model23.B 1 ++ [step23.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_8 :
    pairCheck (model23.B 8 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_9 :
    pairCheck (model23.B 9 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints23 (owner : Fin 10) :
    (model23.insert step23).B owner = model24.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([4710000000000, 9000000000000], [450000000000,
      -9000000000000]) none none (.next ([5160000000000], [1755000000000]) none none (.next
      ([1710000000000, 9000000000000], [1710000000000, 9000000000000]) none none (.next
      ([1710000000000, 9000000000000], [3045000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([0], [6465000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-450000000000, 9000000000000], [5160000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-1755000000000], [6915000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1710000000000,
      -9000000000000], [3420000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3045000000000, 9000000000000], [4755000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2))
      (.terminal (some (3, 1, 2)) none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7500000000000, 0], [1140000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7290000000000, -9000000000000],
      [1710000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5310000000000, 0],
      [1710000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1470000000000],
      [690000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([360000000000, -9000000000000],
      [210000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1290000000000,
      -9000000000000], [2160000000000, 0]) (some (0, 4, 1)) (some (0, 1, 1)) (.next ([570000000000],
      [1620000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([570000000000], [6930000000000])
      (some (0, 1, 1)) (some (0, 1, 2)) (.next ([450000000000, -9000000000000], [5550000000000,
      9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0, 0], [1710000000000,
      9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1140000000000, -9000000000000],
      [8640000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 3)) (.next ([-1710000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1710000000000, -9000000000000], [7020000000000, 9000000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-690000000000], [2160000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-210000000000, -9000000000000], [570000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2160000000000, 0], [3450000000000, -9000000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-1620000000000], [2190000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6930000000000], [7500000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-5550000000000,
      -9000000000000], [6000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3)))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2040000000000, -9000000000000], [240000000000,
      9000000000000]) none none (.next ([3750000000000], [3285000000000]) none none (.next
      ([1710000000000, 9000000000000], [1710000000000, 9000000000000]) none none (.next
      ([1710000000000, 9000000000000], [3045000000000, -9000000000000]) none none (.next ([0],
      [6465000000000, 9000000000000]) none none (.next ([-240000000000, -9000000000000],
      [2280000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3285000000000],
      [7035000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1710000000000, -9000000000000],
      [3420000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3045000000000,
      9000000000000], [4755000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([1680000000000], [30000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([2040000000000, -9000000000000], [240000000000, 9000000000000]) (some
      (0, 4, 1)) (some (0, 4, 1)) (.next ([7290000000000, -9000000000000], [1710000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5310000000000, 0], [1710000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([360000000000, -9000000000000],
      [210000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2280000000000],
      [5250000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([570000000000], [1620000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([570000000000], [6930000000000]) (some (0, 4, 1))
      (some (0, 4, 2)) (.next ([570000000000, -9000000000000], [6960000000000, 9000000000000]) (some
      (0, 4, 2)) (some (0, 4, 2)) (.next ([60000000000], [2220000000000]) (some (0, 4, 2)) (some (0,
      4, 2)) (.next ([0, 0], [1710000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([-30000000000], [1710000000000]) (some (0, 4, 2)) (some (0, 4, 3)) (.next
      ([-240000000000, -9000000000000], [2280000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1710000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-1710000000000, -9000000000000], [7020000000000, 9000000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-210000000000, -9000000000000], [570000000000, 0]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-5250000000000], [7530000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-1620000000000], [2190000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6930000000000], [7500000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-6960000000000,
      -9000000000000], [7530000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2220000000000],
      [2280000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1, 3)) (some (4, 1,
      0)) (some (4, 1, 3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2085000000000, 9000000000000], [855000000000,
      -9000000000000]) none none (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) none none (.next ([1230000000000, -9000000000000], [1335000000000,
      9000000000000]) none none (.next ([2940000000000], [4380000000000]) none none (.next
      ([1710000000000, 9000000000000], [3045000000000, -9000000000000]) none none (.next ([0],
      [6465000000000, 9000000000000]) none none (.next ([-855000000000, 9000000000000],
      [2940000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1710000000000, -9000000000000],
      [3420000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1335000000000,
      -9000000000000], [2565000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-4380000000000], [7320000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3045000000000,
      9000000000000], [4755000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7500000000000, 0], [1140000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7290000000000, -9000000000000],
      [1710000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2565000000000],
      [750000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5310000000000, 0], [1710000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([360000000000, -9000000000000],
      [210000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1230000000000,
      -9000000000000], [1335000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next
      ([870000000000], [1125000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2565000000000],
      [6060000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([570000000000], [1620000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([855000000000, -9000000000000], [7770000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 2)) (.next ([570000000000], [6930000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0, 0], [1710000000000, 9000000000000]) (some (0, 4,
      2)) (some (0, 4, 2)) (.next ([-1140000000000, -9000000000000], [8640000000000, 9000000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-1710000000000, -9000000000000], [9000000000000,
      0]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-750000000000], [3315000000000]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-1710000000000, -9000000000000], [7020000000000, 9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-210000000000, -9000000000000], [570000000000, 0])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-1335000000000, -9000000000000], [2565000000000,
      0]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-1125000000000], [1995000000000]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-6060000000000], [8625000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([-1620000000000], [2190000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-7770000000000, -9000000000000], [8625000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6930000000000], [7500000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([8145000000000, 9000000000000], [1230000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([6435000000000], [2940000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([4725000000000, -9000000000000], [2940000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 3)) (.next ([0, 0], [1710000000000,
      9000000000000]) (some (3, 0, 3)) (some (3, 0, 3)) (.next ([-1230000000000, 9000000000000],
      [9375000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([-2940000000000], [9375000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2940000000000], [7665000000000, -9000000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1710000000000, -9000000000000], [3420000000000,
      18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1,
      3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6375000000000], [150000000000]) (some (10, 1,
      12)) (some (10, 2, 12)) (.next ([5205000000000], [435000000000]) (some (10, 2, 12)) (some (10,
      2, 12)) (.next ([7785000000000], [840000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6630000000000], [750000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7785000000000], [1035000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6195000000000], [900000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6435000000000], [945000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([1320000000000], [195000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4110000000000], [720000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6195000000000], [1095000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6060000000000], [1140000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5685000000000], [1320000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5490000000000], [1320000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7410000000000], [1785000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7215000000000], [1980000000000]) (some (10, 2, 12)) (some (10, 2, 12))
      fan19Owner0Part4))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([450000000000, -9000000000000], [300000000000,
      9000000000000]) none none (.next ([2160000000000], [3345000000000]) none none (.next
      ([1710000000000, 9000000000000], [3045000000000, -9000000000000]) none none (.next
      ([960000000000, 9000000000000], [2160000000000]) none none (.next ([0], [6465000000000,
      9000000000000]) none none (.next ([-300000000000, -9000000000000], [750000000000, 0]) none
      none (.next ([-3345000000000], [5505000000000]) none none (.next ([-3045000000000,
      9000000000000], [4755000000000, 0]) none none (.next ([-2160000000000], [3120000000000,
      9000000000000]) none none (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([450000000000, -9000000000000], [300000000000,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([855000000000, -9000000000000],
      [1710000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1710000000000,
      9000000000000], [4725000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([2160000000000], [7590000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1710000000000,
      9000000000000], [7290000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([450000000000, -9000000000000], [7590000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([0, 0], [7290000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next
      ([-300000000000, -9000000000000], [750000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next
      ([-1710000000000, -9000000000000], [2565000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-4725000000000, 9000000000000], [6435000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-7590000000000], [9750000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-7290000000000,
      9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-7590000000000,
      0], [8040000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1,
      2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6375000000000], [150000000000]) (some (10, 1,
      12)) (some (10, 2, 12)) (.next ([5205000000000], [435000000000]) (some (10, 2, 12)) (some (10,
      2, 12)) (.next ([6630000000000], [750000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([1665000000000], [240000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7860000000000], [1140000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6195000000000], [900000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6435000000000], [945000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([1320000000000], [195000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7860000000000], [1335000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4110000000000], [720000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6195000000000], [1095000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6060000000000], [1140000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5685000000000], [1320000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5490000000000], [1320000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7485000000000], [2085000000000]) (some (10, 2, 12)) (some (10, 2, 12))
      fan20Owner0Part4))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) none none (.next ([2085000000000], [3045000000000]) none none (.next
      ([1335000000000, 9000000000000], [2085000000000]) none none (.next ([1710000000000,
      9000000000000], [3045000000000, -9000000000000]) none none (.next ([0], [6465000000000,
      9000000000000]) none none (.next ([0, -9000000000000], [375000000000, 0]) none none (.next
      ([-1710000000000, -9000000000000], [3420000000000, 18000000000000]) none none (.next
      ([-3045000000000], [5130000000000]) none none (.next ([-2085000000000], [3420000000000,
      9000000000000]) none none (.next ([-3045000000000, 9000000000000], [4755000000000, 0]) none
      none (.terminal none none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([855000000000, -9000000000000],
      [1710000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1710000000000,
      9000000000000], [4725000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([2085000000000], [7290000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1710000000000,
      9000000000000], [7290000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([375000000000, -9000000000000], [7290000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([0, 0], [7290000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([0,
      -9000000000000], [375000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-1710000000000,
      -9000000000000], [2565000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4725000000000,
      9000000000000], [6435000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-7290000000000], [9375000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-7290000000000,
      9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-7290000000000,
      0], [7665000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1,
      2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6375000000000], [150000000000]) (some (12, 1,
      6)) (some (12, 2, 6)) (.next ([8625000000000], [330000000000]) (some (12, 2, 6)) (some (12, 2,
      6)) (.next ([7530000000000], [615000000000]) (some (12, 2, 6)) (some (12, 2, 6)) (.next
      ([5205000000000], [435000000000]) (some (12, 2, 6)) (some (12, 2, 6)) (.next ([6630000000000],
      [750000000000]) (some (12, 2, 6)) (some (12, 2, 6)) (.next ([6000000000000], [735000000000])
      (some (12, 2, 6)) (some (12, 2, 6)) (.next ([6195000000000], [900000000000]) (some (12, 2, 6))
      (some (12, 2, 6)) (.next ([6435000000000], [945000000000]) (some (12, 2, 6)) (some (12, 2, 6))
      (.next ([1320000000000], [195000000000]) (some (12, 2, 6)) (some (12, 2, 6)) (.next
      ([4725000000000], [795000000000]) (some (12, 2, 6)) (some (12, 2, 6)) (.next ([4110000000000],
      [720000000000]) (some (12, 2, 6)) (some (12, 2, 6)) (.next ([6195000000000], [1095000000000])
      (some (12, 2, 6)) (some (12, 2, 6)) (.next ([6060000000000], [1140000000000]) (some (12, 2,
      6)) (some (12, 2, 6)) (.next ([5685000000000], [1320000000000]) (some (12, 2, 6)) (some (12,
      2, 6)) (.next ([5490000000000], [1320000000000]) (some (12, 2, 6)) (some (12, 2, 6))
      fan22Owner0Part4))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([195000000000], [15000000000]) (some (0, 6, 2))
      (some (6, 6, 2)) (.next ([7590000000000, 0], [960000000000, 9000000000000]) (some (6, 6, 2))
      (some (6, 6, 3)) (.next ([7500000000000, 0], [1140000000000, 9000000000000]) (some (6, 6, 3))
      (some (6, 6, 3)) (.next ([7290000000000, 0], [1335000000000, 9000000000000]) (some (6, 6, 3))
      (some (6, 6, 3)) (.next ([7290000000000, -9000000000000], [1710000000000, 9000000000000])
      (some (6, 6, 3)) (some (6, 6, 3)) (.next ([7590000000000], [2145000000000]) (some (6, 6, 3))
      (some (6, 6, 3)) (.next ([7500000000000], [2325000000000]) (some (6, 1, 3)) (some (6, 1, 3))
      (.next ([5310000000000, 0], [1710000000000, 9000000000000]) (some (6, 1, 3)) (some (6, 1, 3))
      (.next ([7290000000000], [2520000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
      ([7290000000000, -9000000000000], [2895000000000, 0]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
      ([5310000000000], [2895000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([360000000000,
      -9000000000000], [210000000000, 9000000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
      ([750000000000], [1530000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([570000000000],
      [1620000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([75000000000], [300000000000])
      (some (6, 1, 3)) (some (6, 1, 3)) fan22Owner2Part0))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6375000000000], [150000000000]) (some (10, 1,
      6)) (some (10, 2, 6)) (.next ([5205000000000], [435000000000]) (some (10, 2, 6)) (some (10, 2,
      6)) (.next ([6630000000000], [750000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([6195000000000], [900000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([6435000000000],
      [945000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([1320000000000], [195000000000])
      (some (10, 2, 6)) (some (10, 2, 6)) (.next ([4110000000000], [720000000000]) (some (10, 2, 6))
      (some (10, 2, 6)) (.next ([6195000000000], [1095000000000]) (some (10, 2, 6)) (some (10, 2,
      6)) (.next ([6060000000000], [1140000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([5685000000000], [1320000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([5490000000000], [1320000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([5175000000000], [1290000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([5820000000000], [1845000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([2580000000000], [840000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([5625000000000],
      [2040000000000]) (some (10, 2, 6)) (some (10, 2, 6)) fan23Owner0Part4))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([8625000000000, -9000000000000], [0,
      9000000000000]) (some (0, 6, 2)) (some (0, 6, 2)) (.next ([6915000000000, -9000000000000],
      [375000000000, 9000000000000]) (some (0, 6, 2)) (some (0, 6, 2)) (.next ([195000000000],
      [15000000000]) (some (0, 6, 2)) (some (0, 6, 2)) (.next ([7590000000000, 0], [960000000000,
      9000000000000]) (some (0, 6, 2)) (some (0, 6, 3)) (.next ([7500000000000, 0], [1140000000000,
      9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([7290000000000, 0], [1335000000000,
      9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([7290000000000, -9000000000000],
      [1710000000000, 9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([6645000000000],
      [1980000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([5310000000000, 0], [1710000000000,
      9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([360000000000, -9000000000000],
      [210000000000, 9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([750000000000],
      [1530000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([570000000000], [1620000000000])
      (some (0, 6, 3)) (some (0, 6, 3)) (.next ([75000000000], [300000000000]) (some (0, 6, 3))
      (some (0, 6, 3)) (.next ([375000000000], [1605000000000]) (some (0, 6, 3)) (some (0, 6, 3))
      (.next ([1335000000000], [7290000000000]) (some (0, 6, 3)) (some (0, 6, 4)) (.next
      ([750000000000], [6840000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([570000000000],
      [6930000000000]) (some (0, 6, 4)) (some (0, 6, 4)) fan23Owner2Part0))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([7665000000000], [1710000000000]) (some (2, 0,
      3)) (some (2, 1, 3)) (.next ([5955000000000, -9000000000000], [3420000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 9000000000000], [7665000000000,
      -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0], [1710000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-1710000000000], [9375000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3420000000000, -9000000000000], [9375000000000,
      0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1710000000000, -9000000000000],
      [3420000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next ([-7665000000000,
      9000000000000], [7665000000000]) (some (0, 3, 3)) (some (0, 3, 3)) (.terminal (some (0, 3, 2))
      (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown190000200000
