/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module


meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint1400001500002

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

namespace ConwaySoifer.Simplified.Certificates.Sint140000150000

open ConwaySoifer.Certificates

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_2 :
    pairCheck (model16.B 2 ++ [step16.q]) 9000000000000 1 3 0 1 100 12 = true := by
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

theorem checkedPair16_9 :
    pairCheck (model16.B 9 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints16 (owner : Fin 10) :
    (model16.insert step16).B owner = model17.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair17_0 :
    pairCheck (model17.B 0 ++ [step17.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair17_1 :
    pairCheck (model17.B 1 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_2 :
    pairCheck (model17.B 2 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_3 :
    pairCheck (model17.B 3 ++ [step17.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair17_6 :
    pairCheck (model17.B 6 ++ [step17.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_7 :
    pairCheck (model17.B 7 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair18_0 :
    pairCheck (model18.B 0 ++ [step18.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair18_1 :
    pairCheck (model18.B 1 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_2 :
    pairCheck (model18.B 2 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_3 :
    pairCheck (model18.B 3 ++ [step18.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair18_7 :
    pairCheck (model18.B 7 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair19_1 :
    pairCheck (model19.B 1 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_2 :
    pairCheck (model19.B 2 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_3 :
    pairCheck (model19.B 3 ++ [step19.q]) 9000000000000 3 5 0 1 100 12 = true := by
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
    pairCheck (model19.B 9 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints19 (owner : Fin 10) :
    (model19.insert step19).B owner = model20.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair20_1 :
    pairCheck (model20.B 1 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_2 :
    pairCheck (model20.B 2 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_3 :
    pairCheck (model20.B 3 ++ [step20.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair20_5 :
    pairCheck (model20.B 5 ++ [step20.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair20_6 :
    pairCheck (model20.B 6 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_7 :
    pairCheck (model20.B 7 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_9 :
    pairCheck (model20.B 9 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints20 (owner : Fin 10) :
    (model20.insert step20).B owner = model21.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair21_1 :
    pairCheck (model21.B 1 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_2 :
    pairCheck (model21.B 2 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 3 5 0 1 100 12 = true := by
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
    pairCheck (model21.B 9 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints21 (owner : Fin 10) :
    (model21.insert step21).B owner = model22.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair22_4 :
    pairCheck (model22.B 4 ++ [step22.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair22_5 :
    pairCheck (model22.B 5 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
    pairCheck (model22.B 9 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints22 (owner : Fin 10) :
    (model22.insert step22).B owner = model23.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair23_4 :
    pairCheck (model23.B 4 ++ [step23.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
    pairCheck (model23.B 9 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints23 (owner : Fin 10) :
    (model23.insert step23).B owner = model24.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4830000000000], [90000000000]) (some (8, 8, 5))
      (some (8, 8, 5)) (.next ([7800000000000], [150000000000]) (some (8, 8, 5)) (some (8, 8, 5))
      (.next ([8220000000000], [480000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next
      ([7140000000000], [480000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next ([8220000000000],
      [570000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next ([4545000000000], [345000000000])
      (some (8, 2, 5)) (some (8, 2, 5)) (.next ([5160000000000], [420000000000]) (some (8, 2, 5))
      (some (8, 2, 5)) (.next ([1080000000000], [90000000000]) (some (8, 2, 5)) (some (8, 2, 5))
      (.next ([255000000000], [30000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next
      ([4875000000000], [675000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next ([5085000000000],
      [705000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next ([7890000000000], [1230000000000])
      (some (8, 2, 5)) (some (8, 2, 5)) (.next ([4995000000000], [795000000000]) (some (8, 2, 5))
      (some (8, 2, 5)) fan16Owner0Part1))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([3780000000000, 0], [135000000000,
      9000000000000]) (some (5, 0, 2)) (some (5, 1, 2)) fan16Owner4Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([7290000000000], [810000000000]) (some (0, 0, 3))
      (some (0, 1, 3)) (.next ([4392000000000], [2340000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([1530000000000], [1368000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([1530000000000], [8100000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0],
      [2340000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-810000000000], [8100000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2340000000000], [6732000000000]) (some (0, 1, 3))
      (some (0, 3, 3)) (.next ([-1368000000000], [2898000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.next ([-8100000000000], [9630000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([3780000000000, 0], [135000000000,
      9000000000000]) (some (3, 0, 5)) (some (3, 5, 5)) (.next ([2625000000000], [840000000000])
      (some (3, 5, 5)) (some (3, 5, 5)) (.next ([1260000000000, 9000000000000], [1260000000000,
      9000000000000]) (some (3, 5, 5)) (some (3, 5, 5)) (.next ([1125000000000], [1395000000000,
      -9000000000000]) (some (3, 5, 5)) (some (3, 5, 5)) (.next ([3465000000000], [4665000000000])
      (some (3, 5, 5)) (some (4, 5, 5)) (.next ([1365000000000, -9000000000000], [2100000000000,
      9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([1125000000000], [2655000000000])
      (some (4, 5, 2)) (some (4, 5, 2)) (.next ([420000000000, 9000000000000], [2205000000000,
      -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([1260000000000, 9000000000000],
      [7290000000000]) (some (4, 5, 2)) (some (4, 5, 3)) (.next ([0, 0], [1260000000000,
      9000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([-135000000000, -9000000000000],
      [3915000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-840000000000],
      [3465000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1260000000000, -9000000000000],
      [2520000000000, 18000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1395000000000,
      9000000000000], [2520000000000, -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-4665000000000], [8130000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2100000000000,
      -9000000000000], [3465000000000, 0]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-2655000000000], [3780000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2205000000000,
      9000000000000], [2625000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-7290000000000],
      [8550000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal (some (0, 5, 3))
      (some (0, 5, 3)) (some (0, 5, 3)))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([1260000000000, 9000000000000], [1260000000000,
      9000000000000]) (some (3, 3, 1)) (some (3, 3, 2)) (.next ([2670000000000, 0], [5490000000000,
      -9000000000000]) (some (3, 3, 2)) (some (3, 3, 2)) (.next ([2670000000000], [6750000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1410000000000, -9000000000000], [8010000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [1260000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-1260000000000, -9000000000000],
      [2520000000000, 18000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-5490000000000,
      9000000000000], [8160000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-6750000000000], [9420000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-8010000000000,
      -9000000000000], [9420000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 3)) (some (3, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4830000000000], [90000000000]) (some (8, 8, 5))
      (some (8, 8, 5)) (.next ([4545000000000], [345000000000]) (some (8, 8, 5)) (some (8, 8, 5))
      (.next ([5160000000000], [420000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next
      ([1080000000000], [90000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next ([255000000000],
      [30000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next ([4875000000000], [675000000000])
      (some (8, 8, 5)) (some (8, 8, 5)) (.next ([5085000000000], [705000000000]) (some (8, 8, 5))
      (some (8, 8, 5)) (.next ([4995000000000], [795000000000]) (some (8, 8, 5)) (some (8, 8, 5))
      (.next ([4830000000000], [1170000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next
      ([4335000000000], [1125000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next ([4740000000000],
      [1260000000000]) (some (8, 8, 5)) (some (8, 8, 6)) (.next ([4545000000000], [1425000000000])
      (some (8, 8, 6)) (some (8, 8, 6)) (.next ([4455000000000], [1515000000000]) (some (8, 8, 6))
      (some (8, 8, 6)) fan19Owner0Part1))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([4392000000000], [2340000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([3495000000000], [5505000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([1227000000000], [2268000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([1155000000000], [5505000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0],
      [2340000000000]) (some (0, 1, 2)) (some (0, 3, 2)) (.next ([-2340000000000], [6732000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-5505000000000], [9000000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([-2268000000000], [3495000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-5505000000000], [6660000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4830000000000], [90000000000]) (some (7, 8, 5))
      (some (7, 8, 5)) (.next ([7530000000000], [180000000000]) (some (7, 8, 5)) (some (7, 8, 5))
      (.next ([7785000000000], [210000000000]) (some (7, 8, 5)) (some (7, 8, 5)) (.next
      ([4545000000000], [345000000000]) (some (7, 8, 5)) (some (8, 8, 5)) (.next ([5160000000000],
      [420000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next ([1080000000000], [90000000000])
      (some (8, 8, 5)) (some (8, 8, 5)) (.next ([255000000000], [30000000000]) (some (8, 8, 5))
      (some (8, 8, 5)) (.next ([4875000000000], [675000000000]) (some (8, 8, 5)) (some (8, 8, 5))
      (.next ([5085000000000], [705000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next
      ([4995000000000], [795000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next ([4830000000000],
      [1170000000000]) (some (8, 8, 5)) (some (8, 8, 5)) fan20Owner0Part1))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([4392000000000], [2340000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([3960000000000], [5415000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([1317000000000], [2643000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([1620000000000], [5415000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0],
      [2340000000000]) (some (0, 1, 2)) (some (0, 3, 2)) (.next ([-2340000000000], [6732000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-5415000000000], [9375000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([-2643000000000], [3960000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-5415000000000], [7035000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4830000000000], [90000000000]) (some (7, 8, 5))
      (some (7, 8, 5)) (.next ([4545000000000], [345000000000]) (some (7, 8, 5)) (some (7, 8, 5))
      (.next ([5160000000000], [420000000000]) (some (7, 8, 5)) (some (7, 8, 5)) (.next
      ([1080000000000], [90000000000]) (some (7, 8, 5)) (some (7, 8, 5)) (.next ([255000000000],
      [30000000000]) (some (7, 8, 5)) (some (7, 8, 5)) (.next ([4875000000000], [675000000000])
      (some (0, 8, 5)) (some (0, 8, 5)) (.next ([5085000000000], [705000000000]) (some (0, 8, 5))
      (some (0, 8, 5)) (.next ([4995000000000], [795000000000]) (some (0, 8, 5)) (some (0, 8, 5))
      (.next ([4830000000000], [1170000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next
      ([4335000000000], [1125000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([4740000000000],
      [1260000000000]) (some (0, 8, 5)) (some (0, 8, 6)) (.next ([4545000000000], [1425000000000])
      (some (0, 8, 6)) (some (0, 8, 6)) (.next ([4455000000000], [1515000000000]) (some (0, 8, 6))
      (some (0, 8, 6)) fan21Owner0Part1))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([2250000000000], [420000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([1290000000000], [960000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([3420000000000], [4290000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([3420000000000], [6000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([2160000000000,
      -9000000000000], [7260000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 3)) (.next
      ([1170000000000], [5580000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0],
      [1710000000000]) (some (4, 1, 3)) (some (4, 1, 4)) (.next ([-420000000000], [2670000000000])
      (some (4, 1, 4)) (some (4, 2, 4)) (.next ([-960000000000], [2250000000000]) (some (4, 2, 4))
      (some (4, 2, 4)) (.next ([-4290000000000], [7710000000000]) (some (4, 2, 4)) (some (4, 2, 4))
      (.next ([-6000000000000], [9420000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-7260000000000, -9000000000000], [9420000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-5580000000000], [6750000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some (0, 2,
      4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([6885000000000, 9000000000000], [3240000000000,
      -9000000000000]) (some (3, 3, 1)) (some (3, 3, 2)) (.next ([5625000000000], [4500000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1260000000000, 9000000000000], [1260000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([4365000000000, -9000000000000],
      [4500000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0], [1260000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3240000000000, 9000000000000],
      [10125000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-4500000000000],
      [10125000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-1260000000000, -9000000000000],
      [2520000000000, 18000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-4500000000000,
      0], [8865000000000, -9000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.terminal (some (3, 1,
      0)) (some (3, 1, 3)) (some (3, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([3240000000000, -9000000000000], [135000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([7740000000000, -9000000000000],
      [1260000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([4365000000000,
      -9000000000000], [4500000000000, 0]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([1125000000000], [3375000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0],
      [1260000000000, 9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([-135000000000,
      -9000000000000], [3375000000000]) (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-1260000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (3, 1, 2)) (.next
      ([-4500000000000, 0], [8865000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([-3375000000000], [4500000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some
      (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([6732000000000], [1260000000000, 9000000000000])
      (some (3, 0, 5)) (some (4, 0, 5)) (.next ([6357000000000], [1440000000000]) (some (4, 0, 5))
      (some (4, 0, 5)) (.next ([6102000000000], [1530000000000]) (some (4, 0, 5)) (some (4, 0, 5))
      (.next ([1065000000000], [375000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next
      ([2232000000000], [1143000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([900000000000],
      [630000000000]) (some (4, 0, 3)) (some (4, 0, 3)) (.next ([3375000000000], [4500000000000])
      (some (4, 0, 3)) (some (4, 0, 3)) (.next ([270000000000, -9000000000000], [360000000000,
      9000000000000]) (some (4, 0, 3)) (some (4, 0, 3)) (.next ([2115000000000, -9000000000000],
      [5760000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([1845000000000],
      [5400000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([0], [1260000000000,
      9000000000000]) (some (4, 2, 3)) (some (4, 5, 3)) (.next ([-1260000000000, -9000000000000],
      [7992000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1440000000000],
      [7797000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1530000000000], [7632000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-375000000000], [1440000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-1143000000000], [3375000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-630000000000], [1530000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-4500000000000], [7875000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-360000000000,
      -9000000000000], [630000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5760000000000,
      -9000000000000], [7875000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5400000000000],
      [7245000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal (some (0, 5, 3)) (some (0, 5,
      3)) (some (0, 5, 3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7740000000000, -9000000000000], [1260000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2700000000000, -9000000000000],
      [885000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([4155000000000,
      -9000000000000], [3960000000000, 0]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([375000000000],
      [3585000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0], [1260000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([-1260000000000, -9000000000000],
      [9000000000000, 0]) (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-885000000000, -9000000000000],
      [3585000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3960000000000, 0],
      [8115000000000, -9000000000000]) (some (0, 1, 2)) (some (3, 1, 2)) (.next ([-3585000000000],
      [3960000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([6732000000000], [1260000000000, 9000000000000])
      (some (3, 0, 5)) (some (4, 0, 5)) (.next ([6357000000000], [1440000000000]) (some (4, 0, 5))
      (some (4, 0, 5)) (.next ([6102000000000], [1530000000000]) (some (4, 0, 5)) (some (4, 0, 5))
      (.next ([1065000000000], [375000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next
      ([900000000000], [630000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([1692000000000],
      [1893000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([3585000000000], [5040000000000])
      (some (4, 0, 3)) (some (4, 0, 3)) (.next ([90000000000], [165000000000]) (some (4, 0, 3))
      (some (4, 0, 3)) (.next ([2325000000000, -9000000000000], [6300000000000, 9000000000000])
      (some (4, 1, 3)) (some (4, 2, 3)) (.next ([2055000000000], [5940000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([0], [1260000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 5,
      3)) (.next ([-1260000000000, -9000000000000], [7992000000000, 9000000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-1440000000000], [7797000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-1530000000000], [7632000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-375000000000], [1440000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-630000000000],
      [1530000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1893000000000], [3585000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5040000000000], [8625000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-165000000000], [255000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-6300000000000, -9000000000000], [8625000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-5940000000000], [7995000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal (some
      (0, 5, 3)) (some (0, 5, 3)) (some (0, 5, 3)))))))))))))))))))))))))


/-- Exact witnesses for the two subintervals of this exclusion. -/
@[expose] def splitWitness18Owner4 : ExclusionHint :=
    (.split (0) (287) (726) (72600) (.witnessedFan (.next ([3780000000000,
      0], [135000000000, 9000000000000]) (some (3, 0, 5)) (some (3, 1, 5)) fan18Owner4Part0))
      (.witnessedFan (.next ([3780000000000, 0], [135000000000, 9000000000000]) (some (3, 0, 5))
      (some (3, 1, 5)) (.next ([7590000000000, 9000000000000], [990000000000, -9000000000000]) (some
      (3, 1, 5)) (some (3, 1, 5)) (.next ([2625000000000], [840000000000]) (some (3, 1, 5)) (some
      (3, 1, 5)) fan18Owner4Part1)))))

/-- Verify the two closed checks before composing the interval split. -/
theorem checkedSplit18_4 :
    ExclusionHint.check (model18.B 4 ++ [step18.q]) 9000000000000
      (model18.caps 4) (model18.ord 4) 12 splitWitness18Owner4 0 1 100 = true := by
  delta splitWitness18Owner4
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end ConwaySoifer.Simplified.Certificates.Sint140000150000
