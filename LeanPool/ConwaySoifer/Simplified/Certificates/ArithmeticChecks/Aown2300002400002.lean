/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown230000240000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown2300002400002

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

namespace ConwaySoifer.Simplified.Certificates.Aown230000240000

open ConwaySoifer.Certificates

theorem checkedPair16_0 :
    pairCheck (model16.B 0 ++ [step16.q]) 9000000000000 0 10 0 1 100 12 = true := by
  rfl

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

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

theorem checkedPair18_6 :
    pairCheck (model18.B 6 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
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

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_4 :
    pairCheck (model21.B 4 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_5 :
    pairCheck (model21.B 5 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_6 :
    pairCheck (model21.B 6 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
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
    pairCheck (model23.B 1 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_2 :
    pairCheck (model23.B 2 ++ [step23.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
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
@[expose] def orientationWitness16Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([3165000000000], [4500000000000]) (some (2, 0,
      1)) (some (4, 0, 2)) (.next ([2070000000000, 9000000000000], [3765000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1095000000000, -9000000000000], [2070000000000,
      9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([2070000000000, 9000000000000],
      [6930000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1335000000000, 0],
      [5595000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0],
      [6930000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4500000000000],
      [7665000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3765000000000, 9000000000000],
      [5835000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2070000000000,
      -9000000000000], [3165000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6930000000000,
      9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-5595000000000,
      9000000000000], [6930000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal
      (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([5820000000000, 9000000000000], [690000000000,
      -9000000000000]) none none (.next ([6510000000000], [1050000000000]) none none (.next
      ([2070000000000, 9000000000000], [2070000000000, 9000000000000]) none none (.next
      ([2070000000000, 9000000000000], [2730000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([1680000000000, -9000000000000], [2760000000000, 0]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([0], [6870000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-690000000000, 9000000000000], [6510000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-1050000000000], [7560000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2070000000000,
      -9000000000000], [4140000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-2730000000000, 9000000000000], [4800000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-2760000000000, 0], [4440000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.terminal (some (3, 1, 2)) none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2820000000000, 9000000000000], [1005000000000,
      -9000000000000]) none none (.next ([1755000000000, -9000000000000], [1320000000000,
      9000000000000]) none none (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) none none (.next ([3825000000000], [4050000000000]) none none (.next
      ([2070000000000, 9000000000000], [2730000000000, -9000000000000]) none none (.next ([0],
      [6870000000000, 9000000000000]) none none (.next ([-1005000000000, 9000000000000],
      [3825000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1320000000000, -9000000000000],
      [3075000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2070000000000,
      -9000000000000], [4140000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-4050000000000], [7875000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2730000000000,
      9000000000000], [4800000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([555000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([6930000000000, 0], [1515000000000,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([6585000000000, 0], [1695000000000,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([6930000000000, -9000000000000],
      [2070000000000, 9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([5385000000000, 0],
      [2070000000000, 9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([1755000000000,
      -9000000000000], [1320000000000, 9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next
      ([4410000000000], [3840000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([180000000000],
      [165000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([1200000000000], [1320000000000])
      (some (0, 5, 1)) (some (0, 5, 2)) (.next ([1035000000000], [1665000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([555000000000], [990000000000]) (some (0, 5, 2)) (some (0, 5, 2))
      (.next ([375000000000], [825000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next
      ([1890000000000], [5040000000000]) (some (0, 5, 2)) (some (0, 5, 3))
      fan18Owner2Part0))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2421000000000, 9000000000000], [1305000000000,
      -9000000000000]) none none (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) none none (.next ([1656000000000, -9000000000000], [1719000000000,
      9000000000000]) none none (.next ([3726000000000], [4449000000000]) none none (.next
      ([2070000000000, 9000000000000], [2730000000000, -9000000000000]) none none (.next ([0],
      [6870000000000, 9000000000000]) none none (.next ([-1305000000000, 9000000000000],
      [3726000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2070000000000, -9000000000000],
      [4140000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1719000000000,
      -9000000000000], [3375000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-4449000000000], [8175000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2730000000000,
      9000000000000], [4800000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([555000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([6930000000000, 0], [1515000000000,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([6585000000000, 0], [1695000000000,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([6930000000000, -9000000000000],
      [2070000000000, 9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([5385000000000, 0],
      [2070000000000, 9000000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([4710000000000],
      [3939000000000]) (some (0, 5, 1)) (some (0, 5, 1)) (.next ([180000000000], [165000000000])
      (some (0, 5, 1)) (some (0, 5, 1)) (.next ([1656000000000, -9000000000000], [1719000000000,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) (.next ([345000000000, -9000000000000],
      [375000000000, 0]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([1101000000000], [1719000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([555000000000], [990000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([375000000000], [825000000000]) (some (0, 5, 2)) (some (0, 5, 2))
      (.next ([936000000000], [2064000000000]) (some (0, 5, 2)) (some (0, 5, 3)) (.next
      ([1890000000000], [5040000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([1710000000000],
      [4875000000000]) (some (0, 5, 3)) (some (0, 5, 3)) fan19Owner2Part0))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness19Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([7695000000000, 9000000000000], [1656000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([5625000000000], [3726000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([3555000000000, -9000000000000],
      [3726000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2070000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 3)) (.next ([-1656000000000, 9000000000000],
      [9351000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([-3726000000000], [9351000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2070000000000, -9000000000000], [4140000000000,
      18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3726000000000], [7281000000000,
      -9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1,
      3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5550000000000], [15000000000]) (some (10, 2,
      12)) (some (10, 2, 12)) (.next ([6240000000000], [60000000000]) (some (10, 2, 12)) (some (10,
      2, 12)) (.next ([6240000000000], [375000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5235000000000], [330000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6024000000000], [636000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7470000000000], [1185000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5925000000000], [1035000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5649000000000], [1041000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4149000000000], [765000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7470000000000], [1500000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([1440000000000], [315000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([615000000000], [135000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5274000000000], [1251000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5550000000000], [1440000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4989000000000], [1386000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([3750000000000], [1065000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4899000000000], [1416000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7155000000000], [2160000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4584000000000], [1416000000000]) (some (10, 2, 12)) (some (10, 2, 12))
      fan20Owner0Part4))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([525000000000, -9000000000000], [195000000000,
      9000000000000]) none none (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) none none (.next ([2595000000000], [2925000000000]) none none (.next
      ([2070000000000, 9000000000000], [2730000000000, -9000000000000]) none none (.next
      ([1350000000000, 9000000000000], [2595000000000]) none none (.next ([0], [6870000000000,
      9000000000000]) none none (.next ([-195000000000, -9000000000000], [720000000000, 0]) (some
      (3, 1, 2)) (some (3, 1, 2)) (.next ([-2070000000000, -9000000000000], [4140000000000,
      18000000000000]) (some (3, 1, 2)) none (.next ([-2925000000000], [5520000000000]) none none
      (.next ([-2730000000000, 9000000000000], [4800000000000, 0]) none none (.next
      ([-2595000000000], [3945000000000, 9000000000000]) none none (.terminal none none
      none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness20Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([525000000000, -9000000000000], [195000000000,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2595000000000], [3960000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2070000000000, 9000000000000], [3765000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1095000000000, -9000000000000],
      [2070000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2595000000000],
      [7125000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2070000000000, 9000000000000],
      [6930000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([525000000000,
      -9000000000000], [7125000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [6930000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([-195000000000,
      -9000000000000], [720000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next
      ([-3960000000000], [6555000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3765000000000,
      9000000000000], [5835000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2070000000000,
      -9000000000000], [3165000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-7125000000000],
      [9720000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-6930000000000, 9000000000000],
      [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-7125000000000, 0],
      [7650000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5550000000000], [15000000000]) (some (10, 2,
      12)) (some (10, 2, 12)) (.next ([6240000000000], [60000000000]) (some (10, 2, 12)) (some (10,
      2, 12)) (.next ([6240000000000], [375000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5235000000000], [330000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6024000000000], [636000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5925000000000], [1035000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7620000000000], [1380000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5649000000000], [1041000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4149000000000], [765000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([1440000000000], [315000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([615000000000], [135000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([7620000000000], [1695000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5274000000000], [1251000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5550000000000], [1440000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4989000000000], [1386000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([3750000000000], [1065000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4899000000000], [1416000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([4584000000000], [1416000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([5175000000000], [1650000000000]) (some (10, 2, 12)) (some (10, 2, 12))
      fan21Owner0Part4))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) none none (.next ([2445000000000], [2730000000000]) none none (.next
      ([2070000000000, 9000000000000], [2730000000000, -9000000000000]) none none (.next
      ([1695000000000, 9000000000000], [2445000000000]) none none (.next ([0], [6870000000000,
      9000000000000]) none none (.next ([0, -9000000000000], [375000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-2070000000000, -9000000000000], [4140000000000, 18000000000000])
      (some (3, 1, 2)) none (.next ([-2730000000000], [5175000000000]) none none (.next
      ([-2730000000000, 9000000000000], [4800000000000, 0]) none none (.next ([-2445000000000],
      [4140000000000, 9000000000000]) none none (.terminal none none none)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2445000000000], [3765000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2070000000000, 9000000000000], [3765000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1095000000000, -9000000000000],
      [2070000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2445000000000],
      [6930000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2070000000000, 9000000000000],
      [6930000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([375000000000,
      -9000000000000], [6930000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [6930000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([0,
      -9000000000000], [375000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next
      ([-3765000000000], [6210000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3765000000000,
      9000000000000], [5835000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2070000000000,
      -9000000000000], [3165000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6930000000000],
      [9375000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-6930000000000, 9000000000000],
      [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-6930000000000, 0],
      [7305000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1, 2))
      (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5550000000000], [15000000000]) (some (12, 2, 7))
      (some (12, 2, 7)) (.next ([8649000000000], [24000000000]) (some (12, 2, 7)) (some (12, 2, 7))
      (.next ([6240000000000], [60000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next
      ([8250000000000], [324000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next ([6240000000000],
      [375000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next ([5235000000000], [330000000000])
      (some (12, 2, 7)) (some (12, 2, 7)) (.next ([6024000000000], [636000000000]) (some (12, 2, 7))
      (some (12, 2, 7)) (.next ([5250000000000], [639000000000]) (some (12, 2, 7)) (some (12, 2, 7))
      (.next ([5925000000000], [1035000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next
      ([5649000000000], [1041000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next
      ([4149000000000], [765000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next ([1440000000000],
      [315000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next ([615000000000], [135000000000])
      (some (12, 2, 7)) (some (12, 2, 7)) (.next ([5274000000000], [1251000000000]) (some (12, 2,
      7)) (some (12, 2, 7)) (.next ([5550000000000], [1440000000000]) (some (12, 2, 7)) (some (12,
      2, 7)) (.next ([4989000000000], [1386000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next
      ([3750000000000], [1065000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next
      ([4899000000000], [1416000000000]) (some (12, 2, 7)) (some (12, 2, 7)) (.next
      ([4584000000000], [1416000000000]) (some (12, 2, 7)) (some (12, 2, 7))
      fan22Owner0Part4))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) (some (0, 4, 2)) (some (4, 4, 2)) (.next ([6930000000000, -9000000000000],
      [2070000000000, 9000000000000]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([7125000000000],
      [2679000000000]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([6930000000000], [3024000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([6930000000000, -9000000000000], [3399000000000, 0])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([150000000000], [195000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([2055000000000], [5070000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([1710000000000], [5220000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([1335000000000, 0], [5595000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 3)) (.next
      ([0, 0], [3405000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0,
      -9000000000000], [375000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-2070000000000,
      -9000000000000], [9000000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-2679000000000], [9804000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-3024000000000], [9954000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-3399000000000,
      0], [10329000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-195000000000], [345000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-5070000000000],
      [7125000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-5220000000000], [6930000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-5595000000000, 9000000000000], [6930000000000,
      -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.terminal (some (4, 2, 3)) (some (4, 2,
      0)) (some (4, 2, 3)))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5550000000000], [15000000000]) (some (10, 12,
      7)) (some (10, 12, 7)) (.next ([6240000000000], [60000000000]) (some (10, 12, 7)) (some (10,
      12, 7)) (.next ([7284000000000], [351000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([6240000000000], [375000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([5235000000000], [330000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([7185000000000], [750000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([6024000000000], [636000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([5925000000000], [1035000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([5649000000000], [1041000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([4149000000000], [765000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([1440000000000], [315000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([615000000000], [135000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([5274000000000], [1251000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([5550000000000], [1440000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([4989000000000], [1386000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([3750000000000], [1065000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([4899000000000], [1416000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([4584000000000], [1416000000000]) (some (10, 12, 7)) (some (10, 12, 7)) (.next
      ([5175000000000], [1650000000000]) (some (10, 12, 7)) (some (10, 12, 7))
      fan23Owner0Part4))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([6930000000000, -9000000000000], [60000000000,
      9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([7611000000000], [1389000000000])
      (some (2, 0, 3)) (some (2, 3, 3)) (.next ([5601000000000], [2070000000000, 9000000000000])
      (some (2, 3, 1)) (some (2, 3, 1)) (.next ([2010000000000], [6990000000000]) (some (2, 3, 1))
      (some (2, 3, 1)) (.next ([0], [2070000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3,
      1)) (.next ([-60000000000, -9000000000000], [6990000000000]) (some (0, 3, 1)) (some (0, 3, 1))
      (.next ([-1389000000000], [9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-2070000000000, -9000000000000], [7671000000000, 9000000000000]) (some (0, 3, 1)) (some (0,
      3, 1)) (.next ([-6990000000000], [9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal
      (some (0, 3, 1)) (some (0, 3, 1)) (some (0, 3, 1)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6990000000000], [2010000000000]) (some (3, 0,
      2)) (some (3, 1, 2)) (.next ([4920000000000, -9000000000000], [4080000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([60000000000, 9000000000000],
      [6930000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [2070000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2010000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-4080000000000, -9000000000000],
      [9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2070000000000, -9000000000000],
      [4140000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-6930000000000,
      9000000000000], [6990000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown230000240000
