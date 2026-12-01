/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext270000280000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext2700002800004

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

theorem checkedPair32_0 :
    pairCheck (model32.B 0 ++ [step32.q]) 9000000000000 1 12 0 1 100 12 = true := by
  rfl

theorem checkedPair32_1 :
    pairCheck (model32.B 1 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_2 :
    pairCheck (model32.B 2 ++ [step32.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair32_5 :
    pairCheck (model32.B 5 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_6 :
    pairCheck (model32.B 6 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_7 :
    pairCheck (model32.B 7 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_9 :
    pairCheck (model32.B 9 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints32 (owner : Fin 10) :
    (model32.insert step32).B owner = model33.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair33_0 :
    pairCheck (model33.B 0 ++ [step33.q]) 9000000000000 1 12 0 1 100 12 = true := by
  rfl

theorem checkedPair33_1 :
    pairCheck (model33.B 1 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_2 :
    pairCheck (model33.B 2 ++ [step33.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair33_5 :
    pairCheck (model33.B 5 ++ [step33.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair33_6 :
    pairCheck (model33.B 6 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_7 :
    pairCheck (model33.B 7 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_8 :
    pairCheck (model33.B 8 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_9 :
    pairCheck (model33.B 9 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints33 (owner : Fin 10) :
    (model33.insert step33).B owner = model34.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair34_1 :
    pairCheck (model34.B 1 ++ [step34.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_5 :
    pairCheck (model34.B 5 ++ [step34.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair34_6 :
    pairCheck (model34.B 6 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_7 :
    pairCheck (model34.B 7 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_8 :
    pairCheck (model34.B 8 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_9 :
    pairCheck (model34.B 9 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints34 (owner : Fin 10) :
    (model34.insert step34).B owner = model35.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair35_1 :
    pairCheck (model35.B 1 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_2 :
    pairCheck (model35.B 2 ++ [step35.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair35_3 :
    pairCheck (model35.B 3 ++ [step35.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair35_4 :
    pairCheck (model35.B 4 ++ [step35.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair35_7 :
    pairCheck (model35.B 7 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_8 :
    pairCheck (model35.B 8 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_9 :
    pairCheck (model35.B 9 ++ [step35.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints35 (owner : Fin 10) :
    (model35.insert step35).B owner = model36.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair36_1 :
    pairCheck (model36.B 1 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_2 :
    pairCheck (model36.B 2 ++ [step36.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair36_3 :
    pairCheck (model36.B 3 ++ [step36.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair36_4 :
    pairCheck (model36.B 4 ++ [step36.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair36_7 :
    pairCheck (model36.B 7 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_8 :
    pairCheck (model36.B 8 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_9 :
    pairCheck (model36.B 9 ++ [step36.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints36 (owner : Fin 10) :
    (model36.insert step36).B owner = model37.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair37_2 :
    pairCheck (model37.B 2 ++ [step37.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_3 :
    pairCheck (model37.B 3 ++ [step37.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_4 :
    pairCheck (model37.B 4 ++ [step37.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair37_5 :
    pairCheck (model37.B 5 ++ [step37.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_7 :
    pairCheck (model37.B 7 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_8 :
    pairCheck (model37.B 8 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_9 :
    pairCheck (model37.B 9 ++ [step37.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints37 (owner : Fin 10) :
    (model37.insert step37).B owner = model38.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair38_0 :
    pairCheck (model38.B 0 ++ [step38.q]) 9000000000000 1 12 0 1 100 12 = true := by
  rfl

theorem checkedPair38_1 :
    pairCheck (model38.B 1 ++ [step38.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair38_2 :
    pairCheck (model38.B 2 ++ [step38.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair38_3 :
    pairCheck (model38.B 3 ++ [step38.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair38_6 :
    pairCheck (model38.B 6 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_7 :
    pairCheck (model38.B 7 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_8 :
    pairCheck (model38.B 8 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_9 :
    pairCheck (model38.B 9 ++ [step38.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints38 (owner : Fin 10) :
    (model38.insert step38).B owner = model39.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair39_1 :
    pairCheck (model39.B 1 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair39_2 :
    pairCheck (model39.B 2 ++ [step39.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_3 :
    pairCheck (model39.B 3 ++ [step39.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_6 :
    pairCheck (model39.B 6 ++ [step39.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_7 :
    pairCheck (model39.B 7 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_8 :
    pairCheck (model39.B 8 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_9 :
    pairCheck (model39.B 9 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints39 (owner : Fin 10) :
    (model39.insert step39).B owner = model40.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness32Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([4725000000000], [135000000000]) (some (6, 0, 2))
      (some (6, 1, 2)) (.next ([5430000000000], [855000000000]) (some (6, 1, 2)) (some (6, 1, 2))
      (.next ([1749000000000], [486000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([4374000000000], [1875000000000]) (some (6, 1, 2)) (some (6, 1, 3)) (.next ([1935000000000],
      [1065000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([2790000000000, 9000000000000],
      [2070000000000, -9000000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([2490000000000],
      [1884000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([3000000000000], [2430000000000])
      (some (6, 1, 3)) (some (6, 1, 3)) (.next ([4365000000000], [3855000000000]) (some (6, 1, 3))
      (some (6, 1, 3)) (.next ([555000000000], [819000000000]) (some (6, 1, 3)) (some (6, 1, 3))
      (.next ([2430000000000, 9000000000000], [3855000000000]) (some (6, 1, 3)) (some (6, 1, 3))
      fan32Owner4Part0))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness32Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([3825000000000], [810000000000]) (some (0, 0, 3))
      (some (0, 1, 3)) (.next ([4635000000000], [4365000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([3564000000000], [4626000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([9000000000], [4365000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0],
      [4626000000000]) (some (0, 1, 2)) (some (0, 3, 2)) (.next ([-810000000000], [4635000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-4365000000000], [9000000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([-4626000000000], [8190000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-4365000000000], [4374000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness33Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([2355000000000], [90000000000]) (some (3, 0, 1))
      (some (4, 0, 1)) fan33Owner3Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness34Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([1374000000000], [252000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) fan34Owner2Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness34Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000], [2385000000000]) (some (3, 0,
      5)) (some (4, 0, 5)) (.next ([2250000000000], [1980000000000]) (some (4, 0, 5)) (some (4, 0,
      5)) (.next ([2250000000000], [2250000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next
      ([3225000000000], [4635000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([2250000000000],
      [3360000000000]) (some (4, 0, 5)) (some (4, 5, 5)) (.next ([2430000000000, 9000000000000],
      [4050000000000, -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([2430000000000,
      9000000000000], [4635000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([2430000000000,
      9000000000000], [5430000000000, -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next
      ([1845000000000], [4635000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([180000000000,
      9000000000000], [2070000000000, -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next
      ([0], [4635000000000]) (some (4, 5, 2)) (some (4, 5, 3)) (.next ([-2385000000000],
      [6885000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1980000000000], [4230000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2250000000000], [4500000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-4635000000000], [7860000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-3360000000000], [5610000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-4050000000000, 9000000000000], [6480000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-4635000000000, 0], [7065000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-5430000000000, 9000000000000], [7860000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-4635000000000], [6480000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2070000000000,
      9000000000000], [2250000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal (some (0, 5, 3))
      (some (0, 5, 3)) (some (0, 5, 3)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness34Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([7860000000000], [1140000000000]) (some (5, 0,
      6)) (some (5, 1, 6)) (.next ([1749000000000], [486000000000]) (some (5, 1, 6)) (some (5, 1,
      6)) (.next ([2055000000000], [735000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([4374000000000], [1875000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([3000000000000],
      [1500000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([4125000000000], [2430000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([2790000000000, 9000000000000], [2070000000000,
      -9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([306000000000], [249000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([4005000000000], [4995000000000]) (some (5, 1, 6))
      (some (5, 1, 6)) (.next ([2430000000000, 9000000000000], [3855000000000]) (some (5, 1, 6))
      (some (5, 1, 6)) (.next ([1290000000000], [2445000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      (.next ([1005000000000], [3495000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([735000000000], [2751000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1290000000000,
      9000000000000], [6570000000000, -9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([555000000000, 9000000000000], [3819000000000, -9000000000000]) (some (5, 1, 6)) (some (5, 1,
      6)) fan34Owner4Part0))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness35Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6390000000000], [150000000000]) (some (9, 12,
      4)) (some (9, 12, 4)) (.next ([6495000000000], [270000000000]) (some (9, 12, 4)) (some (9, 12,
      4)) (.next ([6435000000000], [345000000000]) (some (9, 12, 4)) (some (9, 12, 4)) (.next
      ([6525000000000], [375000000000]) (some (9, 12, 4)) (some (9, 12, 4)) (.next ([6360000000000],
      [525000000000]) (some (9, 12, 4)) (some (9, 12, 4)) fan35Owner0Part5))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness35Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([5250000000000], [3750000000000, -9000000000000])
      (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2820000000000], [2430000000000]) (some (2, 0, 2))
      (some (3, 0, 2)) (.next ([2430000000000, 9000000000000], [6570000000000, -9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 9000000000000], [2820000000000, -9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2430000000000, 9000000000000]) (some (3, 0,
      2)) (some (3, 0, 2)) (.next ([-3750000000000, 9000000000000], [9000000000000, -9000000000000])
      (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2430000000000], [5250000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-6570000000000, 9000000000000], [9000000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-2820000000000, 9000000000000], [2820000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness36Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6390000000000], [150000000000]) (some (9, 0, 4))
      (some (9, 12, 4)) (.next ([6495000000000], [270000000000]) (some (9, 12, 4)) (some (9, 12, 4))
      (.next ([6435000000000], [345000000000]) (some (9, 12, 4)) (some (9, 12, 4))
      fan36Owner0Part5))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness36Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2751000000000], [1875000000000]) (some (2, 0,
      1)) (some (2, 0, 2)) (.next ([4626000000000], [3819000000000, -9000000000000]) (some (2, 0,
      2)) (some (2, 0, 2)) (.next ([2430000000000, 9000000000000], [6570000000000, -9000000000000])
      (some (2, 0, 2)) (some (3, 0, 2)) (.next ([555000000000, 9000000000000], [2196000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2430000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-1875000000000], [4626000000000])
      (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-3819000000000, 9000000000000], [8445000000000,
      -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-6570000000000, 9000000000000],
      [9000000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2196000000000, 9000000000000],
      [2751000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness37Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6390000000000], [150000000000]) (some (9, 0,
      12)) (some (9, 0, 12)) (.next ([6495000000000], [270000000000]) (some (9, 0, 12)) (some (9, 0,
      12)) (.next ([6435000000000], [345000000000]) (some (9, 0, 12)) (some (9, 0, 12))
      fan37Owner0Part5))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness37Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([6075000000000, 9000000000000], [195000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2625000000000], [300000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([3645000000000], [2625000000000])
      (some (2, 0, 2)) (some (3, 0, 2)) (.next ([2430000000000, 9000000000000], [6570000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2430000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-195000000000, 9000000000000],
      [6270000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-300000000000, 9000000000000],
      [2925000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2625000000000],
      [6270000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6570000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness38Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6804000000000, 9000000000000], [321000000000,
      -9000000000000]) (some (5, 0, 2)) (some (5, 1, 2)) (.next ([6180000000000, 9000000000000],
      [390000000000, -9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1935000000000],
      [816000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([4374000000000], [2751000000000])
      (some (5, 1, 2)) (some (5, 1, 3)) (.next ([3750000000000], [2820000000000]) (some (5, 1, 3))
      (some (5, 1, 3)) (.next ([1380000000000], [1440000000000]) (some (5, 1, 3)) (some (5, 1, 3))
      (.next ([4005000000000], [5190000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next
      ([2430000000000, 9000000000000], [5190000000000, 0]) (some (5, 1, 3)) (some (5, 1, 3)) (.next
      ([1185000000000], [6570000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([1254000000000],
      [7125000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([69000000000], [555000000000])
      (some (5, 1, 3)) (some (5, 1, 3)) (.next ([0, 0], [2430000000000, 9000000000000]) (some (5, 1,
      3)) (some (5, 1, 3)) (.next ([-321000000000, 9000000000000], [7125000000000, 0]) (some (5, 1,
      3)) (some (5, 2, 3)) (.next ([-390000000000, 9000000000000], [6570000000000, 0]) (some (5, 2,
      3)) (some (5, 2, 3)) (.next ([-816000000000], [2751000000000]) (some (5, 2, 3)) (some (5, 2,
      3)) (.next ([-2751000000000], [7125000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-2820000000000], [6570000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-1440000000000], [2820000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-5190000000000], [9195000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next ([-5190000000000,
      0], [7620000000000, 9000000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-6570000000000], [7755000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([-7125000000000], [8379000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next ([-555000000000],
      [624000000000]) (some (5, 2, 3)) (some (5, 2, 5)) (.terminal (some (5, 2, 5)) (some (0, 2, 5))
      (some (5, 2, 5)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness39Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000], [135000000000]) (some (5, 0, 6))
      (some (5, 1, 6)) (.next ([1575000000000], [120000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      (.next ([6249000000000], [621000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([6555000000000], [870000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1749000000000],
      [486000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([4875000000000], [1695000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([2055000000000], [735000000000]) (some (5, 1, 6))
      (some (5, 1, 6)) (.next ([4374000000000], [1875000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      (.next ([4554000000000], [2196000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([4860000000000], [2445000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([4125000000000],
      [2430000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([2805000000000], [1710000000000])
      (some (5, 1, 3)) (some (5, 1, 3)) (.next ([2790000000000, 9000000000000], [2070000000000,
      -9000000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([306000000000], [249000000000])
      (some (5, 1, 3)) (some (5, 1, 3)) (.next ([2430000000000, 9000000000000], [4995000000000])
      (some (5, 1, 3)) (some (5, 1, 4)) fan39Owner4Part0))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness39Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6804000000000, 9000000000000], [321000000000,
      -9000000000000]) (some (5, 0, 2)) (some (5, 1, 2)) (.next ([6180000000000, 9000000000000],
      [390000000000, -9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1935000000000],
      [816000000000]) (some (5, 1, 2)) (some (5, 1, 2)) fan39Owner5Part0))))

end ConwaySoifer.Simplified.Certificates.Sext270000280000
