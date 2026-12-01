/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown240000250000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown2400002500002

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

namespace ConwaySoifer.Simplified.Certificates.Aown240000250000

open ConwaySoifer.Certificates

theorem checkedPair16_0 :
    pairCheck (model16.B 0 ++ [step16.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_3 :
    pairCheck (model16.B 3 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
    pairCheck (model17.B 3 ++ [step17.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
    pairCheck (model18.B 5 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair20_2 :
    pairCheck (model20.B 2 ++ [step20.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair20_3 :
    pairCheck (model20.B 3 ++ [step20.q]) 9000000000000 0 4 0 1 100 12 = true := by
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

theorem checkedPair20_7 :
    pairCheck (model20.B 7 ++ [step20.q]) 9000000000000 2 4 0 1 100 12 = true := by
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

theorem checkedPair21_2 :
    pairCheck (model21.B 2 ++ [step21.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_4 :
    pairCheck (model21.B 4 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_5 :
    pairCheck (model21.B 5 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair22_2 :
    pairCheck (model22.B 2 ++ [step22.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair22_3 :
    pairCheck (model22.B 3 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_4 :
    pairCheck (model22.B 4 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_5 :
    pairCheck (model22.B 5 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair23_4 :
    pairCheck (model23.B 4 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 2 4 0 1 100 12 = true := by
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
@[expose] def orientationWitness17Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([7335000000000], [945000000000]) (some (8, 2,
      11)) (some (8, 3, 11)) (.next ([2880000000000], [405000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([1890000000000], [270000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([7530000000000], [1155000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([2610000000000], [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1125000000000],
      [210000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7530000000000], [1470000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1530000000000], [315000000000]) (some (8, 3, 11))
      (some (8, 3, 11)) (.next ([7335000000000], [1875000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([2565000000000], [720000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([2295000000000], [720000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7125000000000],
      [2280000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([525000000000], [195000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([6810000000000], [2595000000000]) (some (8, 3,
      11)) (some (8, 3, 11)) (.next ([2160000000000], [930000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) fan17Owner0Part2))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([435000000000, -9000000000000], [285000000000,
      9000000000000]) none none (.next ([2595000000000], [2940000000000]) none none (.next
      ([2160000000000, 9000000000000], [2655000000000, -9000000000000]) none none (.next
      ([1440000000000, 9000000000000], [2595000000000]) none none (.next ([0], [6975000000000,
      9000000000000]) none none (.next ([-285000000000, -9000000000000], [720000000000, 0]) (some
      (3, 1, 2)) none (.next ([-2940000000000], [5535000000000]) none none (.next ([-2655000000000,
      9000000000000], [4815000000000, 0]) none none (.next ([-2595000000000], [4035000000000,
      9000000000000]) none none (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([435000000000, -9000000000000], [285000000000,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2595000000000], [3855000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2160000000000, 9000000000000], [3570000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1110000000000, -9000000000000],
      [2160000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2595000000000],
      [7125000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2160000000000, 9000000000000],
      [6840000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([435000000000,
      -9000000000000], [7125000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [6840000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([-285000000000,
      -9000000000000], [720000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next
      ([-3855000000000], [6450000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3570000000000,
      9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2160000000000,
      -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-7125000000000],
      [9720000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-6840000000000, 9000000000000],
      [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-7125000000000, 0],
      [7560000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6480000000000], [255000000000]) (some (11, 2,
      11)) (some (11, 3, 11)) (.next ([2880000000000], [405000000000]) (some (8, 3, 11)) (some (8,
      3, 11)) (.next ([1890000000000], [270000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([2610000000000], [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7410000000000],
      [1215000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1125000000000], [210000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7605000000000], [1425000000000]) (some (8, 3,
      11)) (some (8, 3, 11)) (.next ([1530000000000], [315000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([7605000000000], [1740000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([2565000000000], [720000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7410000000000],
      [2145000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2295000000000], [720000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7200000000000], [2550000000000]) (some (8, 3,
      11)) (some (8, 3, 11)) (.next ([525000000000], [195000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([6885000000000], [2865000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      fan18Owner0Part2))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([360000000000, -9000000000000], [15000000000,
      9000000000000]) none none (.next ([2160000000000, 9000000000000], [2160000000000,
      9000000000000]) none none (.next ([2520000000000], [2670000000000]) none none (.next
      ([2160000000000, 9000000000000], [2655000000000, -9000000000000]) none none (.next
      ([1785000000000, 9000000000000], [2520000000000]) none none (.next ([0], [6975000000000,
      9000000000000]) none none (.next ([-15000000000, -9000000000000], [375000000000, 0]) (some (3,
      1, 2)) (some (3, 1, 2)) (.next ([-2160000000000, -9000000000000], [4320000000000,
      18000000000000]) (some (3, 1, 2)) none (.next ([-2670000000000], [5190000000000]) none none
      (.next ([-2655000000000, 9000000000000], [4815000000000, 0]) none none (.next
      ([-2520000000000], [4305000000000, 9000000000000]) none none (.terminal none none
      none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([360000000000, -9000000000000], [15000000000,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2520000000000], [3585000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2160000000000, 9000000000000], [3570000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1110000000000, -9000000000000],
      [2160000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2520000000000],
      [6855000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2160000000000, 9000000000000],
      [6840000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([360000000000,
      -9000000000000], [6855000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [6840000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([-15000000000,
      -9000000000000], [375000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next
      ([-3585000000000], [6105000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3570000000000,
      9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2160000000000,
      -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6855000000000],
      [9375000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-6840000000000, 9000000000000],
      [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-6855000000000, 0],
      [7215000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6480000000000], [360000000000]) (some (11, 2,
      11)) (some (11, 3, 11)) (.next ([2880000000000], [405000000000]) (some (8, 3, 11)) (some (8,
      3, 11)) (.next ([1890000000000], [270000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([2610000000000], [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7410000000000],
      [1320000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1125000000000], [210000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7605000000000], [1530000000000]) (some (8, 3,
      11)) (some (8, 3, 11)) (.next ([1530000000000], [315000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([7605000000000], [1845000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([2565000000000], [720000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7410000000000],
      [2250000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2295000000000], [720000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7200000000000], [2655000000000]) (some (8, 3,
      11)) (some (8, 3, 11)) (.next ([525000000000], [195000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([2160000000000], [930000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      fan19Owner0Part2))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2160000000000, 9000000000000], [2160000000000,
      9000000000000]) none none (.next ([2520000000000], [2565000000000]) none none (.next
      ([2160000000000, 9000000000000], [2655000000000, -9000000000000]) none none (.next
      ([1890000000000, 9000000000000], [2520000000000]) none none (.next ([90000000000,
      -9000000000000], [270000000000, 0]) none none (.next ([0], [6975000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2160000000000, -9000000000000], [4320000000000,
      18000000000000]) (some (3, 1, 2)) none (.next ([-2565000000000], [5085000000000]) none none
      (.next ([-2655000000000, 9000000000000], [4815000000000, 0]) none none (.next
      ([-2520000000000], [4410000000000, 9000000000000]) none none (.next ([-270000000000, 0],
      [360000000000, -9000000000000]) none none (.terminal none none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([2520000000000], [3480000000000]) (some (2, 4,
      1)) (some (3, 4, 2)) (.next ([2160000000000, 9000000000000], [3570000000000, -9000000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1110000000000, -9000000000000], [2160000000000,
      9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2520000000000], [6750000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2160000000000, 9000000000000], [6840000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([360000000000, -9000000000000],
      [6750000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0], [6840000000000,
      -9000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([-3480000000000], [6000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3570000000000, 9000000000000], [5730000000000, 0])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2160000000000, -9000000000000], [3270000000000])
      (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6750000000000], [9270000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([-6840000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([-6750000000000, 0], [7110000000000, -9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1,
      2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([8115000000000], [375000000000]) (some (8, 2,
      11)) (some (8, 3, 11)) (.next ([5025000000000], [375000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([7905000000000], [780000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([2880000000000], [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1890000000000],
      [270000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([7590000000000], [1095000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2610000000000], [405000000000]) (some (8, 3, 11))
      (some (8, 3, 11)) (.next ([7185000000000], [1305000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([1125000000000], [210000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([1530000000000], [315000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([6780000000000],
      [1500000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([6465000000000], [1500000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2565000000000], [720000000000]) (some (8, 3, 11))
      (some (8, 3, 11)) (.next ([2295000000000], [720000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      (.next ([525000000000], [195000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      fan20Owner0Part2))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([2880000000000], [405000000000]) (some (8, 2,
      11)) (some (8, 3, 11)) (.next ([1890000000000], [270000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([2610000000000], [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([1125000000000], [210000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1530000000000],
      [315000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2565000000000], [720000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2295000000000], [720000000000]) (some (8, 3, 11))
      (some (8, 3, 11)) (.next ([525000000000], [195000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      (.next ([2160000000000], [930000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([1125000000000], [525000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([720000000000],
      [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1755000000000], [1125000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1440000000000], [1125000000000]) (some (8, 3,
      11)) (some (8, 3, 11)) (.next ([4755000000000], [3870000000000]) (some (8, 3, 11)) (some (8,
      3, 11)) (.next ([210000000000], [195000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      fan21Owner0Part2))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1440000000000, 0], [345000000000,
      9000000000000]) none none (.next ([3240000000000, 0], [1785000000000, 9000000000000]) none
      none (.next ([1800000000000], [1440000000000]) (some (3, 4, 3)) (some (3, 4, 3)) (.next
      ([2160000000000, 9000000000000], [2160000000000, 9000000000000]) (some (3, 4, 3)) (some (3, 4,
      3)) (.next ([2160000000000, 9000000000000], [2655000000000, -9000000000000]) (some (3, 4, 3))
      (some (3, 4, 3)) (.next ([375000000000], [705000000000, -9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([720000000000, 9000000000000], [1815000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([375000000000], [7680000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([0], [6975000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-345000000000, -9000000000000], [1785000000000, 9000000000000]) (some (0, 4, 3)) (some (0,
      4, 3)) (.next ([-1785000000000, -9000000000000], [5025000000000, 9000000000000]) (some (0, 4,
      3)) (some (1, 4, 3)) (.next ([-1440000000000], [3240000000000]) (some (1, 4, 3)) (some (1, 4,
      3)) (.next ([-2160000000000, -9000000000000], [4320000000000, 18000000000000]) (some (1, 4,
      3)) (some (4, 4, 3)) (.next ([-2655000000000, 9000000000000], [4815000000000, 0]) (some (4, 4,
      3)) (some (4, 4, 3)) (.next ([-705000000000, 9000000000000], [1080000000000, -9000000000000])
      (some (4, 4, 3)) none (.next ([-1815000000000], [2535000000000, 9000000000000]) none none
      (.next ([-7680000000000], [8055000000000]) none none (.terminal none none
      none)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([2880000000000], [405000000000]) (some (8, 2,
      11)) (some (8, 3, 11)) (.next ([1890000000000], [270000000000]) (some (8, 3, 11)) (some (8, 3,
      11)) (.next ([2610000000000], [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([1125000000000], [210000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1530000000000],
      [315000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2565000000000], [720000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([2295000000000], [720000000000]) (some (8, 3, 11))
      (some (8, 3, 11)) (.next ([525000000000], [195000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      (.next ([2160000000000], [930000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next
      ([1125000000000], [525000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([720000000000],
      [405000000000]) (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1755000000000], [1125000000000])
      (some (8, 3, 11)) (some (8, 3, 11)) (.next ([1440000000000], [1125000000000]) (some (8, 3,
      11)) (some (8, 3, 11)) (.next ([4890000000000], [4110000000000]) (some (8, 3, 11)) (some (8,
      3, 11)) (.next ([210000000000], [195000000000]) (some (8, 3, 11)) (some (8, 3, 11))
      fan22Owner0Part2))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([7800000000000, 9000000000000], [840000000000,
      -9000000000000]) none none (.next ([1440000000000, 0], [345000000000, 9000000000000]) none
      none (.next ([3480000000000, -9000000000000], [3000000000000, 0]) (some (4, 2, 3)) (some (4,
      2, 3)) (.next ([2160000000000, 9000000000000], [2160000000000, 9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([2160000000000, 9000000000000], [2655000000000, -9000000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([720000000000, 9000000000000], [1815000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([825000000000], [7815000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([0], [6975000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-840000000000, 9000000000000], [8640000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-345000000000, -9000000000000], [1785000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-3000000000000, 0], [6480000000000, -9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-2160000000000, -9000000000000], [4320000000000,
      18000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-2655000000000, 9000000000000],
      [4815000000000, 0]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-1815000000000],
      [2535000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-7815000000000],
      [8640000000000]) (some (4, 2, 3)) none (.terminal none none none)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([360000000000, -9000000000000], [15000000000,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 3)) fan23Owner2Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([1080000000000, 0], [135000000000,
      -9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([3375000000000], [1080000000000,
      9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([2160000000000, 9000000000000],
      [2160000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([3360000000000, 0],
      [3840000000000, -9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([2280000000000],
      [3705000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([3360000000000], [6000000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([1080000000000], [2295000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([1200000000000, -9000000000000], [8160000000000, 9000000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([0], [2160000000000, 9000000000000]) (some (3, 0,
      4)) (some (3, 4, 4)) (.next ([-135000000000, 9000000000000], [1215000000000, -9000000000000])
      (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-1080000000000, -9000000000000], [4455000000000,
      9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-2160000000000, -9000000000000],
      [4320000000000, 18000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-3840000000000,
      9000000000000], [7200000000000, -9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next
      ([-3705000000000], [5985000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-6000000000000], [9360000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-2295000000000], [3375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-8160000000000,
      -9000000000000], [9360000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.terminal (some (0, 4,
      2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown240000250000
