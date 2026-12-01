/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext270000280000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext2700002800002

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

namespace ConwaySoifer.Simplified.Certificates.Sext270000280000

open ConwaySoifer.Certificates

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_5 :
    pairCheck (model16.B 5 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_6 :
    pairCheck (model16.B 6 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_7 :
    pairCheck (model16.B 7 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_8 :
    pairCheck (model16.B 8 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_9 :
    pairCheck (model16.B 9 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints16 (owner : Fin 10) :
    (model16.insert step16).B owner = model17.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair17_1 :
    pairCheck (model17.B 1 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_2 :
    pairCheck (model17.B 2 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_3 :
    pairCheck (model17.B 3 ++ [step17.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair17_4 :
    pairCheck (model17.B 4 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_6 :
    pairCheck (model17.B 6 ++ [step17.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_7 :
    pairCheck (model17.B 7 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_8 :
    pairCheck (model17.B 8 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints17 (owner : Fin 10) :
    (model17.insert step17).B owner = model18.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair18_1 :
    pairCheck (model18.B 1 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_2 :
    pairCheck (model18.B 2 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_3 :
    pairCheck (model18.B 3 ++ [step18.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair18_4 :
    pairCheck (model18.B 4 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_6 :
    pairCheck (model18.B 6 ++ [step18.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_7 :
    pairCheck (model18.B 7 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_8 :
    pairCheck (model18.B 8 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints18 (owner : Fin 10) :
    (model18.insert step18).B owner = model19.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair19_0 :
    pairCheck (model19.B 0 ++ [step19.q]) 9000000000000 0 14 0 1 100 12 = true := by
  rfl

theorem checkedPair19_1 :
    pairCheck (model19.B 1 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_2 :
    pairCheck (model19.B 2 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_4 :
    pairCheck (model19.B 4 ++ [step19.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_5 :
    pairCheck (model19.B 5 ++ [step19.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair19_6 :
    pairCheck (model19.B 6 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_7 :
    pairCheck (model19.B 7 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_9 :
    pairCheck (model19.B 9 ++ [step19.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints19 (owner : Fin 10) :
    (model19.insert step19).B owner = model20.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair20_0 :
    pairCheck (model20.B 0 ++ [step20.q]) 9000000000000 3 14 0 1 100 12 = true := by
  rfl

theorem checkedPair20_1 :
    pairCheck (model20.B 1 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_2 :
    pairCheck (model20.B 2 ++ [step20.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_5 :
    pairCheck (model20.B 5 ++ [step20.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair20_6 :
    pairCheck (model20.B 6 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_7 :
    pairCheck (model20.B 7 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_8 :
    pairCheck (model20.B 8 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_9 :
    pairCheck (model20.B 9 ++ [step20.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints20 (owner : Fin 10) :
    (model20.insert step20).B owner = model21.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair21_0 :
    pairCheck (model21.B 0 ++ [step21.q]) 9000000000000 3 14 0 1 100 12 = true := by
  rfl

theorem checkedPair21_1 :
    pairCheck (model21.B 1 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_2 :
    pairCheck (model21.B 2 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_6 :
    pairCheck (model21.B 6 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_7 :
    pairCheck (model21.B 7 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_8 :
    pairCheck (model21.B 8 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_9 :
    pairCheck (model21.B 9 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints21 (owner : Fin 10) :
    (model21.insert step21).B owner = model22.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair22_0 :
    pairCheck (model22.B 0 ++ [step22.q]) 9000000000000 3 14 0 1 100 12 = true := by
  rfl

theorem checkedPair22_1 :
    pairCheck (model22.B 1 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_2 :
    pairCheck (model22.B 2 ++ [step22.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_5 :
    pairCheck (model22.B 5 ++ [step22.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_6 :
    pairCheck (model22.B 6 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_7 :
    pairCheck (model22.B 7 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair23_1 :
    pairCheck (model23.B 1 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_2 :
    pairCheck (model23.B 2 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_8 :
    pairCheck (model23.B 8 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_9 :
    pairCheck (model23.B 9 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints23 (owner : Fin 10) :
    (model23.insert step23).B owner = model24.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6390000000000], [150000000000]) (some (14, 2,
      6)) (some (14, 2, 6)) (.next ([7875000000000], [270000000000]) (some (14, 2, 6)) (some (14, 2,
      6)) (.next ([1590000000000], [60000000000]) (some (14, 2, 6)) (some (14, 2, 6)) (.next
      ([7905000000000], [375000000000]) (some (14, 2, 6)) (some (14, 2, 6)) (.next ([6435000000000],
      [345000000000]) (some (14, 2, 6)) (some (14, 2, 6)) (.next ([6360000000000], [525000000000])
      (some (14, 2, 6)) (some (14, 2, 6)) (.next ([345000000000], [30000000000]) (some (14, 2, 6))
      (some (14, 2, 6)) fan16Owner0Part6))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([4950000000000, 9000000000000], [4050000000000,
      -9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2430000000000, 9000000000000],
      [2430000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2520000000000],
      [6480000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([90000000000, -9000000000000],
      [6480000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0, 0], [2430000000000,
      9000000000000]) (some (0, 3, 1)) (some (3, 3, 1)) (.next ([-4050000000000, 9000000000000],
      [9000000000000, 0]) (some (3, 3, 1)) (some (3, 3, 2)) (.next ([-2430000000000,
      -9000000000000], [4860000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-6480000000000], [9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-6480000000000,
      0], [6570000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([6480000000000], [90000000000, -9000000000000])
      (some (3, 0, 3)) (some (3, 1, 3)) (.next ([6480000000000], [2520000000000]) (some (2, 1, 3))
      (some (2, 1, 3)) (.next ([2430000000000, 9000000000000], [2430000000000, 9000000000000]) (some
      (2, 1, 3)) (some (2, 1, 3)) (.next ([4050000000000, -9000000000000], [4950000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0], [2430000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-90000000000, 9000000000000],
      [6570000000000, -9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2520000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2430000000000, -9000000000000],
      [4860000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-4950000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (0, 3, 3)) (some (0, 3, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6390000000000], [150000000000]) (some (11, 14,
      6)) (some (11, 14, 6)) (.next ([1590000000000], [60000000000]) (some (11, 14, 6)) (some (11,
      14, 6)) (.next ([6435000000000], [345000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next
      ([6360000000000], [525000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next
      ([345000000000], [30000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next ([6105000000000],
      [735000000000]) (some (11, 14, 6)) (some (12, 14, 6)) (.next ([6135000000000], [840000000000])
      (some (12, 14, 6)) (some (12, 14, 6)) fan17Owner0Part6))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000, 0], [2196000000000,
      -9000000000000]) (some (4, 0, 1)) (some (4, 1, 2)) (.next ([4875000000000], [4626000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1710000000000], [1890000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([2076000000000], [2550000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([2430000000000, 9000000000000], [4995000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([1050000000000], [2916000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([720000000000, 9000000000000], [3105000000000, -9000000000000]) (some (4, 1, 2)) (some
      (4, 1, 2)) (.next ([0, 0], [2430000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([-2196000000000, 9000000000000], [7071000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([-4626000000000], [9501000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-1890000000000], [3600000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-2550000000000], [4626000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-4995000000000,
      9000000000000], [7425000000000, 0]) (some (0, 1, 2)) (some (0, 1, 4)) (.next
      ([-2916000000000], [3966000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3105000000000,
      9000000000000], [3825000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1,
      4)) (some (0, 1, 4)) (some (0, 1, 4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6390000000000], [150000000000]) (some (11, 14,
      6)) (some (11, 14, 6)) (.next ([1590000000000], [60000000000]) (some (11, 14, 6)) (some (11,
      14, 6)) (.next ([6435000000000], [345000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next
      ([6360000000000], [525000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next
      ([345000000000], [30000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next ([6105000000000],
      [735000000000]) (some (11, 14, 6)) (some (12, 14, 6)) (.next ([6135000000000], [840000000000])
      (some (12, 14, 6)) (some (12, 14, 6)) fan18Owner0Part6))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([5190000000000, 0], [1380000000000,
      -9000000000000]) (some (4, 0, 1)) (some (4, 1, 2)) (.next ([3825000000000], [1710000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([5190000000000], [3810000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([1710000000000], [1890000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([1575000000000], [2235000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([1365000000000], [2100000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([2430000000000,
      9000000000000], [4995000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([720000000000, 9000000000000], [3105000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([0, 0], [2430000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-1380000000000, 9000000000000], [6570000000000, -9000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.next ([-1710000000000], [5535000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3810000000000], [9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-1890000000000], [3600000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-2235000000000], [3810000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-2100000000000], [3465000000000]) (some (0, 1, 2)) (some (0, 1, 4)) (.next ([-4995000000000,
      9000000000000], [7425000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3105000000000,
      9000000000000], [3825000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1,
      4)) (some (0, 1, 4)) (some (0, 1, 4)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([2430000000000, 9000000000000], [1290000000000,
      -9000000000000]) (some (2, 4, 1)) (some (4, 4, 1)) (.next ([6480000000000], [3720000000000])
      (some (4, 0, 1)) (some (4, 0, 1)) (.next ([4050000000000, -9000000000000], [2430000000000,
      9000000000000]) (some (4, 0, 1)) (some (4, 0, 1)) (.next ([2430000000000, 9000000000000],
      [2430000000000, 9000000000000]) (some (4, 0, 1)) (some (4, 1, 1)) (.next ([2430000000000,
      9000000000000], [4050000000000, -9000000000000]) (some (4, 1, 1)) (some (4, 1, 1)) (.next
      ([0], [2430000000000, 9000000000000]) (some (4, 1, 1)) (some (4, 1, 2)) (.next
      ([-1290000000000, 9000000000000], [3720000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-3720000000000], [10200000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-2430000000000, -9000000000000], [6480000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-2430000000000, -9000000000000], [4860000000000, 18000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.next ([-4050000000000, 9000000000000], [6480000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([3480000000000], [90000000000]) (some (2, 4, 1))
      (some (3, 4, 1)) (.next ([6000000000000, 9000000000000], [570000000000, -9000000000000]) (some
      (3, 4, 1)) (some (3, 4, 1)) (.next ([4050000000000, -9000000000000], [2430000000000,
      9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([3570000000000], [3000000000000])
      (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2430000000000, 9000000000000], [2430000000000,
      9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2430000000000, 9000000000000],
      [4050000000000, -9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([1140000000000,
      -9000000000000], [3000000000000]) (some (3, 4, 1)) (some (3, 4, 2)) (.next ([0],
      [2430000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-90000000000],
      [3570000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-570000000000, 9000000000000],
      [6570000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2430000000000, -9000000000000],
      [6480000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3000000000000], [6570000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2430000000000, -9000000000000], [4860000000000,
      18000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-4050000000000, 9000000000000],
      [6480000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3000000000000], [4140000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (4, 1,
      2)) (some (4, 1, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([4374000000000], [501000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([501000000000], [315000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([5145000000000], [5190000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([4644000000000], [4875000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([2430000000000,
      9000000000000], [5190000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1929000000000,
      9000000000000], [4875000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-501000000000],
      [4875000000000]) (some (4, 1, 2)) (some (4, 2, 2)) (.next ([-315000000000], [816000000000])
      (some (4, 2, 2)) (some (4, 2, 2)) (.next ([-5190000000000], [10335000000000]) (some (4, 2, 2))
      (some (4, 2, 3)) (.next ([-4875000000000], [9519000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-5190000000000, 0], [7620000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 4))
      (.next ([-4875000000000, 0], [6804000000000, 9000000000000]) (some (4, 2, 4)) (some (4, 2, 4))
      (.terminal (some (4, 2, 4)) (some (0, 2, 4)) (some (4, 2, 4)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([2106000000000], [645000000000]) (some (2, 4, 1))
      (some (3, 4, 1)) (.next ([5181000000000, 9000000000000], [1944000000000, -9000000000000])
      (some (3, 4, 1)) (some (3, 4, 1)) (.next ([4050000000000, -9000000000000], [2430000000000,
      9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2430000000000, 9000000000000],
      [2430000000000, 9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2751000000000],
      [4374000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([321000000000, -9000000000000],
      [4374000000000]) (some (3, 4, 1)) (some (3, 4, 2)) (.next ([0], [2430000000000,
      9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-645000000000], [2751000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1944000000000, 9000000000000], [7125000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2430000000000, -9000000000000], [6480000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2430000000000, -9000000000000], [4860000000000,
      18000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-4374000000000], [7125000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-4374000000000], [4695000000000, -9000000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (4, 1, 2)) (some (4, 1,
      2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6390000000000], [150000000000]) (some (11, 14,
      6)) (some (11, 14, 6)) (.next ([1590000000000], [60000000000]) (some (11, 14, 6)) (some (11,
      14, 6)) (.next ([6435000000000], [345000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next
      ([6360000000000], [525000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next
      ([345000000000], [30000000000]) (some (11, 14, 6)) (some (11, 14, 6)) (.next ([3135000000000],
      [360000000000]) (some (11, 14, 6)) (some (12, 14, 6)) (.next ([6105000000000], [735000000000])
      (some (12, 14, 6)) (some (12, 14, 6)) fan23Owner0Part6))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([6930000000000, 9000000000000], [2430000000000,
      -9000000000000]) (some (2, 4, 1)) (some (3, 4, 1)) (.next ([4050000000000, -9000000000000],
      [2430000000000, 9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2430000000000,
      9000000000000], [2430000000000, 9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next
      ([4500000000000], [4860000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2430000000000,
      9000000000000], [4050000000000, -9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next
      ([1620000000000], [2880000000000]) (some (3, 4, 1)) (some (3, 4, 2)) (.next ([2070000000000,
      -9000000000000], [4860000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0],
      [2430000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-2430000000000,
      9000000000000], [9360000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2430000000000,
      -9000000000000], [6480000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2430000000000,
      -9000000000000], [4860000000000, 18000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-4860000000000], [9360000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4050000000000,
      9000000000000], [6480000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2880000000000],
      [4500000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4860000000000], [6930000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (4, 1,
      2)) (some (4, 1, 2)))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Sext270000280000
