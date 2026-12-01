/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown170000180000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1700001800002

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

namespace ConwaySoifer.Simplified.Certificates.Aown170000180000

open ConwaySoifer.Certificates

theorem checkedPair16_0 :
    pairCheck (model16.B 0 ++ [step16.q]) 9000000000000 6 8 0 1 100 12 = true := by
  rfl

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_2 :
    pairCheck (model16.B 2 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair16_3 :
    pairCheck (model16.B 3 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair16_4 :
    pairCheck (model16.B 4 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_6 :
    pairCheck (model16.B 6 ++ [step16.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_7 :
    pairCheck (model16.B 7 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair16_8 :
    pairCheck (model16.B 8 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints16 (owner : Fin 10) :
    (model16.insert step16).B owner = model17.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair17_3 :
    pairCheck (model17.B 3 ++ [step17.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair17_4 :
    pairCheck (model17.B 4 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_5 :
    pairCheck (model17.B 5 ++ [step17.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair17_6 :
    pairCheck (model17.B 6 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_7 :
    pairCheck (model17.B 7 ++ [step17.q]) 9000000000000 1 4 0 1 100 12 = true := by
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
    pairCheck (model18.B 3 ++ [step18.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair18_4 :
    pairCheck (model18.B 4 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_5 :
    pairCheck (model18.B 5 ++ [step18.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair18_6 :
    pairCheck (model18.B 6 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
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
    pairCheck (model19.B 3 ++ [step19.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair19_4 :
    pairCheck (model19.B 4 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_5 :
    pairCheck (model19.B 5 ++ [step19.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair19_6 :
    pairCheck (model19.B 6 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_7 :
    pairCheck (model19.B 7 ++ [step19.q]) 9000000000000 2 4 0 1 100 12 = true := by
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
    pairCheck (model20.B 3 ++ [step20.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair20_4 :
    pairCheck (model20.B 4 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_5 :
    pairCheck (model20.B 5 ++ [step20.q]) 9000000000000 0 4 0 1 100 12 = true := by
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

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_4 :
    pairCheck (model21.B 4 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_5 :
    pairCheck (model21.B 5 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_7 :
    pairCheck (model21.B 7 ++ [step21.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_8 :
    pairCheck (model21.B 8 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_9 :
    pairCheck (model21.B 9 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints21 (owner : Fin 10) :
    (model21.insert step21).B owner = model22.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair22_3 :
    pairCheck (model22.B 3 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_4 :
    pairCheck (model22.B 4 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_5 :
    pairCheck (model22.B 5 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_7 :
    pairCheck (model22.B 7 ++ [step22.q]) 9000000000000 2 4 0 1 100 12 = true := by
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

theorem checkedPair23_3 :
    pairCheck (model23.B 3 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_4 :
    pairCheck (model23.B 4 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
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
@[expose] def orientationWitness16Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([2250000000000, 0], [5985000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 1, 2)) (.next ([2250000000000], [7515000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([720000000000, -9000000000000], [7515000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0], [1530000000000, 9000000000000]) (some (3, 1,
      2)) (some (3, 1, 3)) (.next ([-5985000000000, 9000000000000], [8235000000000, -9000000000000])
      (some (3, 1, 3)) (some (3, 1, 3)) (.next ([-7515000000000], [9765000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-7515000000000], [8235000000000, -9000000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1, 3)) (some (0, 1, 3)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([6120000000000], [3120000000000]) (some (2, 3,
      1)) none (.next ([3150000000000, 9000000000000], [2970000000000, -9000000000000]) none none
      (.next ([1530000000000, 9000000000000], [1530000000000, 9000000000000]) none none (.next
      ([1530000000000, 9000000000000], [3210000000000, -9000000000000]) none none (.next
      ([90000000000, -9000000000000], [4500000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0], [6270000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3120000000000], [9240000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2970000000000,
      9000000000000], [6120000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1530000000000,
      -9000000000000], [3060000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3210000000000, 9000000000000], [4740000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-4500000000000, 0], [4590000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.terminal (some (3, 1, 2)) (some (3, 1, 2)) (some (3, 1, 2)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7500000000000, 0], [1020000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7470000000000, -9000000000000],
      [1530000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([3240000000000, 0],
      [1530000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([4500000000000],
      [2880000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2970000000000, -9000000000000],
      [4410000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([510000000000],
      [3750000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([360000000000], [4140000000000])
      (some (0, 4, 1)) (some (0, 4, 2)) (.next ([510000000000], [6990000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([120000000000], [3990000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([90000000000, -9000000000000], [4500000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([0, 0], [1530000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-1020000000000, -9000000000000], [8520000000000, 9000000000000]) (some (0, 1, 2)) (some (0,
      1, 3)) (.next ([-1530000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some
      (0, 1, 3)) (.next ([-1530000000000, -9000000000000], [4770000000000, 9000000000000]) (some (0,
      1, 3)) (some (0, 1, 3)) (.next ([-2880000000000], [7380000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-4410000000000, -9000000000000], [7380000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-3750000000000], [4260000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.next
      ([-4140000000000], [4500000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-6990000000000], [7500000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-3990000000000], [4110000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-4500000000000,
      0], [4590000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([2880000000000], [90000000000]) (some (9, 1, 9))
      (some (9, 2, 9)) (.next ([1260000000000], [135000000000]) (some (9, 2, 9)) (some (9, 2, 9))
      (.next ([2040000000000], [375000000000]) (some (9, 2, 9)) (some (9, 2, 9)) (.next
      ([1905000000000], [510000000000]) (some (9, 2, 9)) (some (9, 2, 9)) (.next ([3765000000000],
      [1110000000000]) (some (9, 2, 9)) (some (9, 2, 9)) (.next ([3765000000000], [1245000000000])
      (some (9, 2, 9)) (some (9, 2, 9)) (.next ([4860000000000], [2610000000000]) (some (9, 2, 9))
      (some (9, 2, 9)) (.next ([3390000000000], [1995000000000]) (some (7, 2, 9)) (some (7, 2, 9))
      (.next ([5745000000000], [3630000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next
      ([3255000000000], [2130000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next ([5745000000000],
      [3765000000000]) (some (7, 2, 9)) (some (7, 2, 9)) fan18Owner0Part1))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([4140000000000], [600000000000]) none none (.next
      ([1530000000000, 9000000000000], [1530000000000, 9000000000000]) none none (.next
      ([1530000000000, 9000000000000], [3210000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([1530000000000, 9000000000000], [4140000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([0, 0], [2610000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-600000000000], [4740000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1530000000000,
      -9000000000000], [3060000000000, 18000000000000]) (some (3, 1, 2)) none (.next
      ([-3210000000000, 9000000000000], [4740000000000, 0]) none none (.next ([-4140000000000],
      [5670000000000, 9000000000000]) none none (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([4140000000000], [2565000000000]) (some (2, 0,
      1)) (some (3, 0, 2)) (.next ([4140000000000], [4860000000000]) (some (3, 0, 2)) (some (3, 0,
      2)) (.next ([2610000000000, -9000000000000], [4860000000000]) (some (3, 0, 2)) (some (3, 0,
      2)) (.next ([765000000000, -9000000000000], [1530000000000, 9000000000000]) (some (3, 0, 2))
      (some (4, 0, 2)) (.next ([1530000000000, 9000000000000], [5175000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1530000000000, 9000000000000], [7470000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [7470000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2565000000000], [6705000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4860000000000], [9000000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-4860000000000, 0], [7470000000000, -9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([-1530000000000, -9000000000000], [2295000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([-5175000000000, 9000000000000], [6705000000000, 0]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([-7470000000000, 9000000000000], [9000000000000, 0]) (some (4, 0,
      2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2)) (some (0, 1, 2)) (some (4, 1,
      2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2595000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([3060000000000, 9000000000000], [1065000000000,
      -9000000000000]) none none (.next ([4125000000000], [3210000000000]) none none (.next
      ([1530000000000, 9000000000000], [1530000000000, 9000000000000]) none none (.next
      ([1530000000000, 9000000000000], [3210000000000, -9000000000000]) none none (.next ([0],
      [6270000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, -9000000000000],
      [2595000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1065000000000, 9000000000000],
      [4125000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3210000000000], [7335000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1530000000000, -9000000000000], [3060000000000,
      18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3210000000000, 9000000000000],
      [4740000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1, 2)) none
      none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([2595000000000], [15000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7500000000000, 0], [1020000000000, 9000000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7470000000000, -9000000000000], [1530000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([4860000000000, 0], [1530000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2595000000000], [4875000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([510000000000], [2130000000000]) (some (0, 4, 1)) (some (0, 4, 1))
      (.next ([1065000000000, -9000000000000], [6405000000000, 9000000000000]) (some (0, 4, 1))
      (some (0, 4, 2)) (.next ([510000000000], [6990000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([30000000000], [2085000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0, 0],
      [1530000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-15000000000],
      [2610000000000]) (some (0, 1, 2)) (some (0, 1, 3)) (.next ([-1020000000000, -9000000000000],
      [8520000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1530000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1530000000000, -9000000000000], [6390000000000, 9000000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-4875000000000], [7470000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2130000000000], [2640000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-6405000000000,
      -9000000000000], [7470000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-6990000000000],
      [7500000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.next ([-2085000000000], [2115000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1, 3)) (some (4, 1, 0)) (some (4, 1,
      3)))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([2880000000000], [90000000000]) (some (9, 1, 9))
      (some (9, 2, 9)) (.next ([1260000000000], [135000000000]) (some (9, 2, 9)) (some (9, 2, 9))
      (.next ([5760000000000], [1020000000000]) (some (9, 2, 9)) (some (9, 2, 9)) (.next
      ([2040000000000], [375000000000]) (some (9, 2, 9)) (some (9, 2, 9)) (.next ([5760000000000],
      [1155000000000]) (some (9, 2, 9)) (some (9, 2, 9)) (.next ([1905000000000], [510000000000])
      (some (9, 2, 9)) (some (9, 2, 9)) (.next ([5871000000000], [1599000000000]) (some (9, 2, 9))
      (some (9, 2, 9)) (.next ([3765000000000], [1110000000000]) (some (7, 2, 9)) (some (7, 2, 9))
      (.next ([3765000000000], [1245000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next
      ([5385000000000], [1905000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next ([6756000000000],
      [2619000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next ([5250000000000], [2040000000000])
      (some (7, 2, 9)) (some (7, 2, 9)) (.next ([6756000000000], [2754000000000]) (some (7, 2, 9))
      (some (7, 2, 9)) (.next ([2991000000000], [1509000000000]) (some (7, 2, 9)) (some (7, 2, 9))
      (.next ([4500000000000], [2415000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next
      ([6381000000000], [3504000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next ([4365000000000],
      [2415000000000]) (some (7, 2, 9)) (some (7, 2, 9)) (.next ([6246000000000], [3639000000000])
      (some (7, 2, 9)) (some (7, 2, 9)) (.next ([3390000000000], [1995000000000]) (some (7, 2, 9))
      (some (7, 2, 9)) fan20Owner0Part1))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3129000000000], [1611000000000]) none none
      (.next ([1530000000000, 9000000000000], [1530000000000, 9000000000000]) none none (.next
      ([1530000000000, 9000000000000], [3129000000000]) none none (.next ([0, 0], [1599000000000,
      -9000000000000]) none none (.next ([-1611000000000], [4740000000000]) (some (3, 1, 2)) none
      (.next ([-1530000000000, -9000000000000], [3060000000000, 18000000000000]) none none (.next
      ([-3129000000000], [4659000000000, 9000000000000]) none none (.terminal none none
      none)))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([3129000000000], [3576000000000]) (some (2, 0,
      1)) (some (3, 0, 2)) (.next ([3129000000000], [5871000000000]) (some (3, 0, 2)) (some (3, 0,
      2)) (.next ([765000000000, -9000000000000], [1530000000000, 9000000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1530000000000, 9000000000000], [5175000000000, -9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1599000000000, -9000000000000], [5871000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1530000000000, 9000000000000], [7470000000000,
      -9000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [7470000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3576000000000], [6705000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5871000000000], [9000000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-1530000000000, -9000000000000], [2295000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-5175000000000, 9000000000000], [6705000000000, 0]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-5871000000000, 0], [7470000000000, -9000000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([-7470000000000, 9000000000000], [9000000000000, 0]) (some (4, 1,
      2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2)) (some (0, 1, 2)) (some (4, 1,
      2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2040000000000, 9000000000000], [960000000000,
      -9000000000000]) none none (.next ([1470000000000, -9000000000000], [1020000000000,
      9000000000000]) none none (.next ([1530000000000, 9000000000000], [1530000000000,
      9000000000000]) none none (.next ([3000000000000], [4230000000000]) none none (.next
      ([1530000000000, 9000000000000], [3210000000000, -9000000000000]) none none (.next ([0],
      [6270000000000, 9000000000000]) none none (.next ([-960000000000, 9000000000000],
      [3000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1020000000000, -9000000000000],
      [2490000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1530000000000,
      -9000000000000], [3060000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-4230000000000], [7230000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3210000000000,
      9000000000000], [4740000000000, 0]) (some (3, 1, 2)) none (.terminal none none
      none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([2490000000000], [129000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7500000000000, 0], [1020000000000, 9000000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7470000000000, -9000000000000], [1530000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5871000000000, 0], [1530000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1470000000000, -9000000000000], [1020000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([990000000000], [990000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([510000000000], [1119000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([2490000000000], [6000000000000]) (some (0, 4, 1)) (some (0, 4, 2))
      (.next ([960000000000, -9000000000000], [7530000000000, 9000000000000]) (some (0, 4, 2)) (some
      (0, 4, 2)) (.next ([510000000000], [6990000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([0, 0], [1530000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-129000000000], [2619000000000]) (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-1020000000000,
      -9000000000000], [8520000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-1530000000000, -9000000000000], [9000000000000, 0]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([-1530000000000, -9000000000000], [7401000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-1020000000000, -9000000000000], [2490000000000, 0]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-990000000000], [1980000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([-1119000000000], [1629000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6000000000000], [8490000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-7530000000000,
      -9000000000000], [8490000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-6990000000000],
      [7500000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1, 3)) (some (4, 1,
      0)) (some (4, 1, 3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([8040000000000, 9000000000000], [1470000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([6510000000000], [3000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([3270000000000], [3000000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1530000000000, 9000000000000], [3240000000000]) (some (3, 0, 2))
      (some (3, 0, 3)) (.next ([0, 0], [1530000000000, 9000000000000]) (some (3, 0, 3)) (some (3, 0,
      3)) (.next ([-1470000000000, 9000000000000], [9510000000000]) (some (3, 0, 3)) (some (3, 1,
      3)) (.next ([-3000000000000], [9510000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-3000000000000], [6270000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3240000000000,
      0], [4770000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1905000000000, 9000000000000], [975000000000,
      -9000000000000]) none none (.next ([1350000000000, -9000000000000], [1155000000000,
      9000000000000]) none none (.next ([1530000000000, 9000000000000], [1530000000000,
      9000000000000]) none none (.next ([2880000000000], [4365000000000]) none none (.next
      ([1530000000000, 9000000000000], [3210000000000, -9000000000000]) none none (.next ([0],
      [6270000000000, 9000000000000]) none none (.next ([-975000000000, 9000000000000],
      [2880000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1155000000000, -9000000000000],
      [2505000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1530000000000,
      -9000000000000], [3060000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-4365000000000], [7245000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3210000000000,
      9000000000000], [4740000000000, 0]) (some (3, 1, 2)) none (.terminal none none
      none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([2505000000000], [249000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7500000000000, 0], [1020000000000, 9000000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7470000000000, -9000000000000], [1530000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5871000000000, 0], [1530000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1350000000000, -9000000000000], [1155000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([870000000000], [1125000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([510000000000], [1119000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([2505000000000], [6120000000000]) (some (0, 4, 1)) (some (0, 4, 2))
      (.next ([975000000000, -9000000000000], [7650000000000, 9000000000000]) (some (0, 4, 2)) (some
      (0, 4, 2)) (.next ([510000000000], [6990000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([0, 0], [1530000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-249000000000], [2754000000000]) (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-1020000000000,
      -9000000000000], [8520000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-1530000000000, -9000000000000], [9000000000000, 0]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([-1530000000000, -9000000000000], [7401000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-1155000000000, -9000000000000], [2505000000000, 0]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-1125000000000], [1995000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([-1119000000000], [1629000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6120000000000], [8625000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-7650000000000,
      -9000000000000], [8625000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-6990000000000],
      [7500000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1, 3)) (some (4, 1,
      0)) (some (4, 1, 3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000, 9000000000000], [1350000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([6495000000000], [2880000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([3255000000000], [2880000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1530000000000, 9000000000000], [3240000000000]) (some (3, 0, 2))
      (some (3, 0, 3)) (.next ([0, 0], [1530000000000, 9000000000000]) (some (3, 0, 3)) (some (3, 0,
      3)) (.next ([-1350000000000, 9000000000000], [9375000000000]) (some (3, 0, 3)) (some (3, 1,
      3)) (.next ([-2880000000000], [9375000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2880000000000], [6135000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3240000000000,
      0], [4770000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6885000000000], [135000000000]) (some (8, 1,
      11)) (some (8, 2, 11)) (.next ([2880000000000], [90000000000]) (some (8, 2, 11)) (some (8, 2,
      11)) (.next ([7995000000000], [615000000000]) (some (8, 2, 11)) (some (9, 2, 11)) (.next
      ([1155000000000], [90000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([7995000000000],
      [750000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([1020000000000], [105000000000])
      (some (9, 2, 11)) (some (9, 2, 11)) (.next ([1260000000000], [135000000000]) (some (9, 2, 11))
      (some (9, 2, 11)) (.next ([6630000000000], [750000000000]) (some (9, 2, 11)) (some (9, 2, 11))
      (.next ([6510000000000], [885000000000]) (some (9, 2, 11)) (some (9, 2, 11))
      fan23Owner0Part3))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1530000000000, 9000000000000], [1530000000000,
      9000000000000]) none none (.next ([360000000000, -9000000000000], [405000000000,
      9000000000000]) none none (.next ([1890000000000], [3615000000000]) none none (.next
      ([1530000000000, 9000000000000], [3210000000000, -9000000000000]) none none (.next
      ([765000000000, 9000000000000], [1890000000000]) none none (.next ([0], [6270000000000,
      9000000000000]) none none (.next ([-1530000000000, -9000000000000], [3060000000000,
      18000000000000]) none none (.next ([-405000000000, -9000000000000], [765000000000, 0]) none
      none (.next ([-3615000000000], [5505000000000]) none none (.next ([-3210000000000,
      9000000000000], [4740000000000, 0]) none none (.next ([-1890000000000], [2655000000000,
      9000000000000]) none none (.terminal none none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([360000000000, -9000000000000], [405000000000,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([765000000000, -9000000000000],
      [1530000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1890000000000],
      [5580000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1530000000000, 9000000000000],
      [5175000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1890000000000],
      [7875000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1530000000000, 9000000000000],
      [7470000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([360000000000,
      -9000000000000], [7875000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [7470000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([-405000000000,
      -9000000000000], [765000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-1530000000000,
      -9000000000000], [2295000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5580000000000],
      [7470000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5175000000000, 9000000000000],
      [6705000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-7875000000000],
      [9765000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-7470000000000, 9000000000000],
      [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-7875000000000, 0],
      [8235000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown170000180000
