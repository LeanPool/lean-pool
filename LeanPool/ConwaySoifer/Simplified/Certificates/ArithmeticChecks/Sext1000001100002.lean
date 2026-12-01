/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext100000110000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext1000001100002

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

namespace ConwaySoifer.Simplified.Certificates.Sext100000110000

open ConwaySoifer.Certificates

theorem checkedPair16_0 :
    pairCheck (model16.B 0 ++ [step16.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_2 :
    pairCheck (model16.B 2 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_4 :
    pairCheck (model16.B 4 ++ [step16.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair16_5 :
    pairCheck (model16.B 5 ++ [step16.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair16_6 :
    pairCheck (model16.B 6 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_7 :
    pairCheck (model16.B 7 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_9 :
    pairCheck (model16.B 9 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints16 (owner : Fin 10) :
    (model16.insert step16).B owner = model17.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair17_0 :
    pairCheck (model17.B 0 ++ [step17.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair17_1 :
    pairCheck (model17.B 1 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_2 :
    pairCheck (model17.B 2 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_4 :
    pairCheck (model17.B 4 ++ [step17.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair17_5 :
    pairCheck (model17.B 5 ++ [step17.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair17_6 :
    pairCheck (model17.B 6 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_7 :
    pairCheck (model17.B 7 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_9 :
    pairCheck (model17.B 9 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints17 (owner : Fin 10) :
    (model17.insert step17).B owner = model18.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair18_0 :
    pairCheck (model18.B 0 ++ [step18.q]) 9000000000000 2 7 0 1 100 12 = true := by
  rfl

theorem checkedPair18_1 :
    pairCheck (model18.B 1 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_2 :
    pairCheck (model18.B 2 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_5 :
    pairCheck (model18.B 5 ++ [step18.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair18_6 :
    pairCheck (model18.B 6 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_7 :
    pairCheck (model18.B 7 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_9 :
    pairCheck (model18.B 9 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints18 (owner : Fin 10) :
    (model18.insert step18).B owner = model19.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair19_0 :
    pairCheck (model19.B 0 ++ [step19.q]) 9000000000000 3 7 0 1 100 12 = true := by
  rfl

theorem checkedPair19_1 :
    pairCheck (model19.B 1 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_2 :
    pairCheck (model19.B 2 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_5 :
    pairCheck (model19.B 5 ++ [step19.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair19_6 :
    pairCheck (model19.B 6 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_7 :
    pairCheck (model19.B 7 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair20_0 :
    pairCheck (model20.B 0 ++ [step20.q]) 9000000000000 2 7 0 1 100 12 = true := by
  rfl

theorem checkedPair20_4 :
    pairCheck (model20.B 4 ++ [step20.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair20_5 :
    pairCheck (model20.B 5 ++ [step20.q]) 9000000000000 0 5 0 1 100 12 = true := by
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
    pairCheck (model20.B 9 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints20 (owner : Fin 10) :
    (model20.insert step20).B owner = model21.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair21_2 :
    pairCheck (model21.B 2 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair21_4 :
    pairCheck (model21.B 4 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_7 :
    pairCheck (model21.B 7 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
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
    pairCheck (model22.B 2 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_3 :
    pairCheck (model22.B 3 ++ [step22.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair22_4 :
    pairCheck (model22.B 4 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_7 :
    pairCheck (model22.B 7 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair23_0 :
    pairCheck (model23.B 0 ++ [step23.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair23_1 :
    pairCheck (model23.B 1 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_2 :
    pairCheck (model23.B 2 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_4 :
    pairCheck (model23.B 4 ++ [step23.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_9 :
    pairCheck (model23.B 9 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints23 (owner : Fin 10) :
    (model23.insert step23).B owner = model24.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000, -9000000000000], [0,
      9000000000000]) (some (3, 1, 2)) (some (5, 1, 2)) (.next ([5400000000000, 9000000000000],
      [225000000000, -9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([3375000000000],
      [225000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([4500000000000], [1125000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([3600000000000, -9000000000000], [1125000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([5400000000000], [2625000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([900000000000, 9000000000000], [900000000000, 9000000000000]) (some
      (5, 1, 2)) (some (5, 1, 2)) (.next ([1800000000000, 9000000000000], [3600000000000,
      -9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([900000000000, 9000000000000],
      [2625000000000, -9000000000000]) (some (5, 1, 2)) (some (5, 1, 3)) (.next ([975000000000],
      [4650000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([900000000000], [4500000000000])
      (some (5, 1, 3)) (some (5, 1, 3)) (.next ([0], [900000000000, 9000000000000]) (some (5, 1, 3))
      (some (5, 1, 3)) (.next ([0, -9000000000000], [4500000000000]) (some (5, 1, 3)) (some (5, 1,
      3)) (.next ([-225000000000, 9000000000000], [5625000000000]) (some (5, 1, 3)) (some (5, 1, 3))
      (.next ([-225000000000], [3600000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next
      ([-1125000000000], [5625000000000]) (some (5, 1, 3)) (some (5, 2, 3)) (.next
      ([-1125000000000], [4725000000000, -9000000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-2625000000000], [8025000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next ([-900000000000,
      -9000000000000], [1800000000000, 18000000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-3600000000000, 9000000000000], [5400000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-2625000000000, 9000000000000], [3525000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-4650000000000], [5625000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-4500000000000], [5400000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.terminal (some (1, 2,
      3)) (some (1, 2, 3)) (some (1, 2, 3)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000, -9000000000000], [0,
      9000000000000]) (some (3, 5, 2)) (some (4, 5, 2)) (.next ([5400000000000, 9000000000000],
      [225000000000, -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([4275000000000],
      [225000000000]) (some (4, 5, 2)) (some (4, 5, 2)) fan17Owner3Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([3375000000000], [1875000000000]) (some (4, 0,
      1)) (some (4, 1, 1)) (.next ([4125000000000], [5250000000000]) (some (4, 1, 1)) (some (4, 1,
      2)) (.next ([900000000000], [2325000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([900000000000], [3225000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([900000000000], [3375000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([750000000000],
      [3375000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([900000000000, 9000000000000],
      [6150000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next ([0], [6150000000000]) (some (3, 1,
      4)) (some (3, 1, 4)) (.next ([-1875000000000], [5250000000000]) (some (0, 1, 4)) (some (0, 1,
      4)) (.next ([-5250000000000], [9375000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-2325000000000, 9000000000000], [3225000000000, -9000000000000]) (some (0, 1, 4)) (some (0,
      1, 4)) (.next ([-3225000000000], [4125000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-3375000000000], [4275000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-3375000000000], [4125000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-6150000000000], [7050000000000, 9000000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.terminal (some (0, 1, 4)) (some (0, 1, 4)) (some (0, 1, 4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([4050000000000], [75000000000]) (some (0, 0, 3))
      (some (0, 1, 3)) (.next ([5475000000000], [375000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([5775000000000], [4125000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([1350000000000], [4425000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0],
      [5850000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-75000000000], [4125000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-375000000000], [5850000000000]) (some (0, 1, 2))
      (some (0, 3, 2)) (.next ([-4125000000000], [9900000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-4425000000000], [5775000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000, -9000000000000], [0,
      9000000000000]) (some (3, 1, 2)) (some (4, 1, 2)) fan19Owner3Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([6675000000000, 9000000000000], [3225000000000,
      -9000000000000]) (some (3, 3, 1)) (some (3, 3, 2)) (.next ([5775000000000], [4125000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([4875000000000, -9000000000000], [4125000000000, 0])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([900000000000, 9000000000000], [900000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0], [900000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3225000000000, 9000000000000],
      [9900000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-4125000000000], [9900000000000])
      (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-4125000000000, 0], [9000000000000,
      -9000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-900000000000, -9000000000000],
      [1800000000000, 18000000000000]) (some (3, 1, 0)) (some (3, 1, 3)) (.terminal (some (3, 1, 3))
      (some (3, 1, 3)) (some (3, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000, -9000000000000], [0,
      9000000000000]) (some (3, 1, 5)) (some (4, 1, 5)) (.next ([3600000000000], [375000000000])
      (some (4, 1, 5)) (some (4, 1, 5)) (.next ([4875000000000], [900000000000]) (some (4, 1, 5))
      (some (4, 1, 5)) fan20Owner3Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([4725000000000], [4275000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([900000000000, 9000000000000], [900000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([4725000000000], [5175000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3825000000000, -9000000000000], [6075000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0, 0], [900000000000,
      9000000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-4275000000000, 9000000000000],
      [9000000000000, -9000000000000]) (some (3, 3, 0)) (some (3, 3, 0)) (.next ([-900000000000,
      -9000000000000], [1800000000000, 18000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next
      ([-5175000000000], [9900000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-6075000000000,
      -9000000000000], [9900000000000, 0]) (some (3, 1, 0)) (some (3, 1, 0)) (.terminal (some (3, 1,
      0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([3825000000000], [900000000000]) (some (2, 0, 1))
      (some (2, 0, 2)) (.next ([4725000000000], [4275000000000, -9000000000000]) (some (2, 0, 2))
      (some (2, 0, 2)) (.next ([900000000000, 9000000000000], [8100000000000, -9000000000000]) (some
      (2, 0, 2)) (some (3, 0, 2)) (.next ([0, 9000000000000], [3825000000000, -9000000000000]) (some
      (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [900000000000, 9000000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([-900000000000], [4725000000000]) (some (3, 0, 2)) (some (3, 1, 2))
      (.next ([-4275000000000, 9000000000000], [9000000000000, -9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-8100000000000, 9000000000000], [9000000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-3825000000000, 9000000000000], [3825000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([900000000000, 9000000000000], [900000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([3375000000000], [5625000000000,
      -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3375000000000], [6525000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([2475000000000, -9000000000000], [7425000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0, 0], [900000000000,
      9000000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-900000000000, -9000000000000],
      [1800000000000, 18000000000000]) (some (3, 3, 0)) (some (3, 3, 0)) (.next ([-5625000000000,
      9000000000000], [9000000000000, -9000000000000]) (some (3, 3, 0)) (some (3, 3, 0)) (.next
      ([-6525000000000], [9900000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-7425000000000,
      -9000000000000], [9900000000000, 0]) (some (3, 1, 0)) (some (3, 1, 0)) (.terminal (some (3, 1,
      0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6450000000000], [1275000000000]) (some (5, 0,
      2)) (some (5, 1, 2)) (.next ([6525000000000], [1350000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([6525000000000, 9000000000000], [1575000000000, -9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([5625000000000], [2475000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([75000000000], [75000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([855000000000], [1620000000000]) (some (3, 1, 2)) (some (4, 1, 2)) (.next ([375000000000],
      [825000000000]) (some (4, 1, 2)) (some (4, 1, 5)) (.next ([1200000000000], [6870000000000])
      (some (4, 1, 5)) (some (0, 1, 5)) (.next ([1125000000000], [7020000000000]) (some (0, 1, 5))
      (some (0, 1, 5)) (.next ([900000000000, 9000000000000], [7245000000000, 0]) (some (0, 1, 5))
      (some (0, 1, 5)) (.next ([0, 0], [900000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 1,
      5)) (.next ([-1275000000000], [7725000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next
      ([-1350000000000], [7875000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1575000000000,
      9000000000000], [8100000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-2475000000000], [8100000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-75000000000],
      [150000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1620000000000], [2475000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-825000000000], [1200000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([-6870000000000], [8070000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-7020000000000], [8145000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-7245000000000, 0], [8145000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.terminal (some (0, 2, 5)) (some (0, 2, 5)) (some (0, 2, 5)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2475000000000], [900000000000]) (some (2, 0, 1))
      (some (2, 0, 2)) (.next ([3375000000000], [5625000000000, -9000000000000]) (some (2, 0, 2))
      (some (2, 0, 2)) (.next ([900000000000, 9000000000000], [8100000000000, -9000000000000]) (some
      (2, 0, 2)) (some (3, 0, 2)) (.next ([0, 9000000000000], [2475000000000, -9000000000000]) (some
      (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [900000000000, 9000000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([-900000000000], [3375000000000]) (some (3, 0, 2)) (some (3, 1, 2))
      (.next ([-5625000000000, 9000000000000], [9000000000000, -9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-8100000000000, 9000000000000], [9000000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-2475000000000, 9000000000000], [2475000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000, -9000000000000], [0,
      9000000000000]) (some (3, 1, 2)) (some (4, 1, 2)) fan23Owner3Part0))

end ConwaySoifer.Simplified.Certificates.Sext100000110000
