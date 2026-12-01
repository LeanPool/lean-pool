/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700002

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

theorem checkedPair16_3 :
    pairCheck (model16.B 3 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_4 :
    pairCheck (model16.B 4 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_5 :
    pairCheck (model16.B 5 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
    pairCheck (model17.B 5 ++ [step17.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
    pairCheck (model19.B 3 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_4 :
    pairCheck (model19.B 4 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_5 :
    pairCheck (model19.B 5 ++ [step19.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
    pairCheck (model20.B 3 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair21_0 :
    pairCheck (model21.B 0 ++ [step21.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair21_1 :
    pairCheck (model21.B 1 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_2 :
    pairCheck (model21.B 2 ++ [step21.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_4 :
    pairCheck (model21.B 4 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_6 :
    pairCheck (model21.B 6 ++ [step21.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_7 :
    pairCheck (model21.B 7 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_8 :
    pairCheck (model21.B 8 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints21 (owner : Fin 10) :
    (model21.insert step21).B owner = model22.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair22_1 :
    pairCheck (model22.B 1 ++ [step22.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_2 :
    pairCheck (model22.B 2 ++ [step22.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair22_3 :
    pairCheck (model22.B 3 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_4 :
    pairCheck (model22.B 4 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_5 :
    pairCheck (model22.B 5 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_7 :
    pairCheck (model22.B 7 ++ [step22.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_8 :
    pairCheck (model22.B 8 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_9 :
    pairCheck (model22.B 9 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints22 (owner : Fin 10) :
    (model22.insert step22).B owner = model23.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair23_0 :
    pairCheck (model23.B 0 ++ [step23.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair23_1 :
    pairCheck (model23.B 1 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_2 :
    pairCheck (model23.B 2 ++ [step23.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair23_3 :
    pairCheck (model23.B 3 ++ [step23.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_4 :
    pairCheck (model23.B 4 ++ [step23.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_9 :
    pairCheck (model23.B 9 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints23 (owner : Fin 10) :
    (model23.insert step23).B owner = model24.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2940000000000, 9000000000000], [1740000000000,
      -9000000000000]) none none (.next ([4680000000000], [3180000000000]) none none (.next
      ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) none none (.next
      ([1440000000000, 9000000000000], [3240000000000, -9000000000000]) none none (.next
      ([60000000000, -9000000000000], [3180000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-1740000000000, 9000000000000], [4680000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3180000000000], [7860000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1440000000000,
      -9000000000000], [2880000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3240000000000, 9000000000000], [4680000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2))
      (.terminal (some (3, 1, 2)) none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7605000000000, 0], [960000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7560000000000, -9000000000000],
      [1440000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([3180000000000],
      [1035000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([3285000000000, 0], [1440000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([3180000000000], [4320000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1740000000000, -9000000000000], [5760000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([480000000000], [3840000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([480000000000], [7125000000000]) (some (0, 4, 1))
      (some (0, 4, 2)) (.next ([105000000000], [2700000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([60000000000, -9000000000000], [3180000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-960000000000, -9000000000000], [8565000000000, 9000000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([-1440000000000, -9000000000000], [9000000000000, 0]) (some (0, 1,
      3)) (some (0, 1, 3)) (.next ([-1035000000000], [4215000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([-1440000000000, -9000000000000], [4725000000000, 9000000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-4320000000000], [7500000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-5760000000000, -9000000000000], [7500000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-3840000000000], [4320000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.next
      ([-7125000000000], [7605000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-2700000000000], [2805000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3)))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2250000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([2880000000000, 9000000000000], [810000000000,
      -9000000000000]) none none (.next ([3690000000000], [3240000000000]) none none (.next
      ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) none none (.next
      ([1440000000000, 9000000000000], [3240000000000, -9000000000000]) none none (.next ([0],
      [6120000000000, 9000000000000]) none none (.next ([0, -9000000000000], [2250000000000, 0])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-810000000000, 9000000000000], [3690000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3240000000000], [6930000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-1440000000000, -9000000000000], [2880000000000, 18000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3240000000000, 9000000000000], [4680000000000, 0])
      (some (3, 1, 2)) none (.terminal none none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([2250000000000, -9000000000000], [0,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7605000000000, 0], [960000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7560000000000, -9000000000000],
      [1440000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([3285000000000, 0],
      [1440000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2250000000000],
      [2025000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2250000000000], [5310000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([480000000000], [3840000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([810000000000, -9000000000000], [6750000000000, 9000000000000]) (some
      (0, 4, 1)) (some (0, 4, 2)) (.next ([480000000000], [7125000000000]) (some (0, 4, 2)) (some
      (0, 4, 2)) (.next ([45000000000], [1770000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([0, 0], [1440000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0,
      -9000000000000], [2250000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3)) (.next ([-960000000000,
      -9000000000000], [8565000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1440000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-1440000000000, -9000000000000], [4725000000000, 9000000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-2025000000000], [4275000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-5310000000000], [7560000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-3840000000000], [4320000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-6750000000000,
      -9000000000000], [7560000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-7125000000000],
      [7605000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.next ([-1770000000000], [1815000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1, 3)) (some (4, 1, 0)) (some (4, 1,
      3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4320000000000], [60000000000]) (some (10, 2,
      10)) (some (10, 2, 10)) (.next ([2592000000000], [93000000000]) (some (10, 2, 10)) (some (10,
      2, 10)) (.next ([5970000000000], [780000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next
      ([6106800000000, 4980000000000], [1041600000000, -2490000000000]) (some (10, 2, 10)) (some
      (10, 2, 10)) (.next ([5116800000000, 4980000000000], [1101600000000, -2490000000000]) (some
      (10, 2, 10)) (some (10, 2, 10)) (.next ([1838400000000, 2490000000000], [398400000000,
      2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([5970000000000],
      [1440000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([3252000000000],
      [873000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([4980000000000],
      [1500000000000]) (some (10, 2, 10)) (some (10, 2, 10)) fan18Owner0Part2))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3210000000000], [1470000000000]) none none
      (.next ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) none none (.next
      ([1440000000000, 9000000000000], [3240000000000, -9000000000000]) none none (.next ([0, 0],
      [1770000000000, -9000000000000]) none none (.next ([-1470000000000], [4680000000000]) (some
      (3, 1, 2)) none (.next ([-1440000000000, -9000000000000], [2880000000000, 18000000000000])
      none none (.next ([-3240000000000, 9000000000000], [4680000000000, 0]) none none (.terminal
      none none none)))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([3210000000000], [3630000000000]) (some (2, 0,
      1)) (some (3, 0, 2)) (.next ([3210000000000], [5790000000000]) (some (3, 0, 2)) (some (3, 0,
      2)) (.next ([720000000000, -9000000000000], [1440000000000, 9000000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1770000000000, -9000000000000], [5790000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1440000000000, 9000000000000], [5400000000000, -9000000000000])
      (some (3, 0, 2)) (some (4, 0, 2)) (.next ([1440000000000, 9000000000000], [7560000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [7560000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3630000000000], [6840000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5790000000000], [9000000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-1440000000000, -9000000000000], [2160000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-5790000000000, 0], [7560000000000, -9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([-5400000000000, 9000000000000], [6840000000000, 0]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([-7560000000000, 9000000000000], [9000000000000, 0]) (some (4, 0,
      2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2)) (some (0, 1, 2)) (some (4, 1,
      2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1800000000000, 9000000000000], [810000000000,
      -9000000000000]) none none (.next ([1440000000000, 9000000000000], [1440000000000,
      9000000000000]) none none (.next ([2610000000000], [4320000000000]) none none (.next
      ([1440000000000, 9000000000000], [3240000000000, -9000000000000]) none none (.next ([0],
      [6120000000000, 9000000000000]) none none (.next ([-810000000000, 9000000000000],
      [2610000000000]) none none (.next ([-1440000000000, -9000000000000], [2880000000000,
      18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-4320000000000], [6930000000000])
      (some (3, 1, 2)) none (.next ([-3240000000000, 9000000000000], [4680000000000, 0]) none none
      (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7605000000000, 0], [960000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7560000000000, -9000000000000],
      [1440000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5790000000000, 0],
      [1440000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2250000000000],
      [600000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1170000000000, -9000000000000],
      [1080000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([735000000000],
      [1035000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([480000000000], [1335000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2250000000000], [6390000000000]) (some (0, 4, 1))
      (some (0, 4, 2)) (.next ([810000000000, -9000000000000], [7830000000000, 9000000000000]) (some
      (0, 4, 2)) (some (0, 4, 2)) (.next ([480000000000], [7125000000000]) (some (0, 4, 2)) (some
      (0, 4, 2)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([-960000000000, -9000000000000], [8565000000000, 9000000000000]) (some (0, 4, 2))
      (some (0, 4, 3)) (.next ([-1440000000000, -9000000000000], [9000000000000, 0]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-1440000000000, -9000000000000], [7230000000000, 9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-600000000000], [2850000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-1080000000000, -9000000000000], [2250000000000, 0]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-1035000000000], [1770000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([-1335000000000], [1815000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6390000000000], [8640000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-7830000000000,
      -9000000000000], [8640000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-7125000000000],
      [7605000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1, 3)) (some (4, 1,
      0)) (some (4, 1, 3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([8190000000000, 9000000000000], [1170000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([6750000000000], [2610000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([3735000000000], [2610000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1440000000000, 9000000000000], [3015000000000]) (some (3, 0, 2))
      (some (3, 0, 3)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (3, 0, 3)) (some (3, 0,
      3)) (.next ([-1170000000000, 9000000000000], [9360000000000]) (some (3, 0, 3)) (some (3, 1,
      3)) (.next ([-2610000000000], [9360000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2610000000000], [6345000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3015000000000,
      0], [4455000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4320000000000], [60000000000]) (some (8, 2, 11))
      (some (8, 2, 11)) (.next ([2592000000000], [93000000000]) (some (8, 2, 11)) (some (8, 2, 11))
      (.next ([7050000000000], [360000000000]) (some (8, 2, 11)) (some (9, 2, 11)) (.next
      ([7785000000000], [780000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([6788400000000,
      2490000000000], [758400000000, 2490000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([7921800000000, 4980000000000], [1041600000000, -2490000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([6390000000000], [1020000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([6106800000000, 4980000000000], [1041600000000, -2490000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([7785000000000], [1440000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([5991600000000, -2490000000000], [1156800000000, 4980000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([5116800000000, 4980000000000], [1101600000000, -2490000000000]) (some (9, 2,
      11)) (some (9, 2, 11)) (.next ([1838400000000, 2490000000000], [398400000000, 2490000000000])
      (some (9, 2, 11)) (some (9, 2, 11)) (.next ([5970000000000], [1440000000000]) (some (9, 2,
      11)) (some (9, 2, 11)) (.next ([7523400000000, 2490000000000], [1838400000000, 2490000000000])
      (some (9, 2, 11)) (some (9, 2, 11)) (.next ([3252000000000], [873000000000]) (some (9, 2, 11))
      (some (9, 2, 11)) (.next ([7125000000000], [2100000000000]) (some (9, 2, 11)) (some (9, 2,
      11)) (.next ([4980000000000], [1500000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([5708400000000, 2490000000000], [1838400000000, 2490000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([6726600000000, -2490000000000], [2236800000000, 4980000000000]) (some (9, 2,
      11)) (some (9, 2, 11)) (.next ([5310000000000], [2100000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([4718400000000, 2490000000000], [1898400000000, 2490000000000]) (some (9, 2,
      11)) (some (9, 2, 11)) fan20Owner0Part2))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([435000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([1440000000000, 9000000000000], [1440000000000,
      9000000000000]) none none (.next ([1875000000000], [3240000000000]) none none (.next
      ([1440000000000, 9000000000000], [3240000000000, -9000000000000]) none none (.next ([0],
      [6120000000000, 9000000000000]) none none (.next ([0, -9000000000000], [435000000000, 0]) none
      none (.next ([-1440000000000, -9000000000000], [2880000000000, 18000000000000]) none none
      (.next ([-3240000000000], [5115000000000]) none none (.next ([-3240000000000, 9000000000000],
      [4680000000000, 0]) none none (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([435000000000, -9000000000000], [0,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([720000000000, -9000000000000],
      [1440000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1875000000000],
      [5400000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1440000000000, 9000000000000],
      [5400000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1875000000000],
      [7560000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1440000000000, 9000000000000],
      [7560000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([435000000000,
      -9000000000000], [7560000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [7560000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([0,
      -9000000000000], [435000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-1440000000000,
      -9000000000000], [2160000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5400000000000],
      [7275000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5400000000000, 9000000000000],
      [6840000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-7560000000000],
      [9435000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-7560000000000, 9000000000000],
      [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-7560000000000, 0],
      [7995000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6510000000000], [705000000000]) (some (0, 0, 4))
      (some (0, 1, 4)) (.next ([5760000000000, 0], [1185000000000, -9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([7200000000000, 9000000000000], [2625000000000, 0]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([5760000000000], [2625000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([1170000000000], [750000000000]) (some (0, 1, 4)) (some (0, 4, 4)) (.next
      ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) (some (0, 4, 4)) (some (0, 4,
      4)) (.next ([690000000000, 9000000000000], [1920000000000, 0]) (some (0, 4, 4)) (some (0, 4,
      4)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next
      ([-705000000000], [7215000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-1185000000000,
      9000000000000], [6945000000000, -9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-2625000000000, 0], [9825000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-2625000000000], [8385000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-750000000000],
      [1920000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-1440000000000, -9000000000000],
      [2880000000000, 18000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-1920000000000,
      0], [2610000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.terminal (some (0, 4,
      0)) (some (0, 4, 0)) (some (0, 4, 0)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4320000000000], [60000000000]) (some (8, 2, 11))
      (some (8, 2, 11)) (.next ([2592000000000], [93000000000]) (some (8, 2, 11)) (some (8, 2, 11))
      (.next ([7050000000000], [360000000000]) (some (8, 2, 11)) (some (9, 2, 11)) (.next
      ([6788400000000, 2490000000000], [758400000000, 2490000000000]) (some (9, 2, 11)) (some (9, 2,
      11)) (.next ([5970000000000], [780000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([6390000000000], [1020000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([6106800000000,
      4980000000000], [1041600000000, -2490000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([5991600000000, -2490000000000], [1156800000000, 4980000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([5116800000000, 4980000000000], [1101600000000, -2490000000000]) (some (9, 2,
      11)) (some (9, 2, 11)) (.next ([1838400000000, 2490000000000], [398400000000, 2490000000000])
      (some (9, 2, 11)) (some (9, 2, 11)) (.next ([5970000000000], [1440000000000]) (some (9, 2,
      11)) (some (9, 2, 11)) (.next ([7155000000000], [1845000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([3252000000000], [873000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([4980000000000], [1500000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([5708400000000,
      2490000000000], [1838400000000, 2490000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([5310000000000], [2100000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([4718400000000,
      2490000000000], [1898400000000, 2490000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([4911600000000, -2490000000000], [2236800000000, 4980000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([3252000000000], [1533000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([4320000000000], [2160000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([6375000000000], [3285000000000]) (some (9, 2, 11)) (some (9, 2, 11))
      fan22Owner0Part2))))))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown160000170000
