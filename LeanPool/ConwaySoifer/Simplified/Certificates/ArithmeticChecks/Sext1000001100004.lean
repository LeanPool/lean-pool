/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext100000110000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext1000001100004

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

theorem checkedPair32_0 :
    pairCheck (model32.B 0 ++ [step32.q]) 9000000000000 3 7 0 1 100 12 = true := by
  rfl

theorem checkedPair32_3 :
    pairCheck (model32.B 3 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_4 :
    pairCheck (model32.B 4 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_5 :
    pairCheck (model32.B 5 ++ [step32.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair32_6 :
    pairCheck (model32.B 6 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_7 :
    pairCheck (model32.B 7 ++ [step32.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_8 :
    pairCheck (model32.B 8 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_9 :
    pairCheck (model32.B 9 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints32 (owner : Fin 10) :
    (model32.insert step32).B owner = model33.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair33_1 :
    pairCheck (model33.B 1 ++ [step33.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair33_2 :
    pairCheck (model33.B 2 ++ [step33.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair33_3 :
    pairCheck (model33.B 3 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair33_4 :
    pairCheck (model33.B 4 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair33_7 :
    pairCheck (model33.B 7 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_8 :
    pairCheck (model33.B 8 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair33_9 :
    pairCheck (model33.B 9 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints33 (owner : Fin 10) :
    (model33.insert step33).B owner = model34.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair34_2 :
    pairCheck (model34.B 2 ++ [step34.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair34_3 :
    pairCheck (model34.B 3 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair34_4 :
    pairCheck (model34.B 4 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair34_5 :
    pairCheck (model34.B 5 ++ [step34.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair34_7 :
    pairCheck (model34.B 7 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_8 :
    pairCheck (model34.B 8 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair34_9 :
    pairCheck (model34.B 9 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints34 (owner : Fin 10) :
    (model34.insert step34).B owner = model35.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair35_0 :
    pairCheck (model35.B 0 ++ [step35.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair35_2 :
    pairCheck (model35.B 2 ++ [step35.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair35_3 :
    pairCheck (model35.B 3 ++ [step35.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair35_4 :
    pairCheck (model35.B 4 ++ [step35.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair35_5 :
    pairCheck (model35.B 5 ++ [step35.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair35_6 :
    pairCheck (model35.B 6 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_8 :
    pairCheck (model35.B 8 ++ [step35.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair35_9 :
    pairCheck (model35.B 9 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints35 (owner : Fin 10) :
    (model35.insert step35).B owner = model36.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair36_0 :
    pairCheck (model36.B 0 ++ [step36.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair36_1 :
    pairCheck (model36.B 1 ++ [step36.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair36_4 :
    pairCheck (model36.B 4 ++ [step36.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair36_5 :
    pairCheck (model36.B 5 ++ [step36.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair36_6 :
    pairCheck (model36.B 6 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_7 :
    pairCheck (model36.B 7 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_8 :
    pairCheck (model36.B 8 ++ [step36.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair36_9 :
    pairCheck (model36.B 9 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints36 (owner : Fin 10) :
    (model36.insert step36).B owner = model37.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair37_0 :
    pairCheck (model37.B 0 ++ [step37.q]) 9000000000000 3 8 0 1 100 12 = true := by
  rfl

theorem checkedPair37_1 :
    pairCheck (model37.B 1 ++ [step37.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_2 :
    pairCheck (model37.B 2 ++ [step37.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_5 :
    pairCheck (model37.B 5 ++ [step37.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_6 :
    pairCheck (model37.B 6 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_7 :
    pairCheck (model37.B 7 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_8 :
    pairCheck (model37.B 8 ++ [step37.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair37_9 :
    pairCheck (model37.B 9 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints37 (owner : Fin 10) :
    (model37.insert step37).B owner = model38.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair38_1 :
    pairCheck (model38.B 1 ++ [step38.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair38_2 :
    pairCheck (model38.B 2 ++ [step38.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair38_6 :
    pairCheck (model38.B 6 ++ [step38.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_7 :
    pairCheck (model38.B 7 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_8 :
    pairCheck (model38.B 8 ++ [step38.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair38_9 :
    pairCheck (model38.B 9 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints38 (owner : Fin 10) :
    (model38.insert step38).B owner = model39.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair39_1 :
    pairCheck (model39.B 1 ++ [step39.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_5 :
    pairCheck (model39.B 5 ++ [step39.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_6 :
    pairCheck (model39.B 6 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_7 :
    pairCheck (model39.B 7 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_8 :
    pairCheck (model39.B 8 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair39_9 :
    pairCheck (model39.B 9 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints39 (owner : Fin 10) :
    (model39.insert step39).B owner = model40.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness32Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000], [375000000000]) (some (0, 0, 5))
      (some (0, 1, 5)) fan32Owner2Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness33Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([8205000000000], [795000000000]) (some (5, 0, 5))
      (some (5, 1, 5)) (.next ([8280000000000], [870000000000]) (some (3, 1, 5)) (some (3, 1, 5))
      (.next ([8280000000000, 9000000000000], [1095000000000, -9000000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) (.next ([7380000000000], [1995000000000]) (some (3, 1, 5)) (some (3, 1, 5))
      (.next ([75000000000], [75000000000]) (some (3, 1, 5)) (some (3, 1, 5)) (.next ([75000000000,
      9000000000000], [300000000000, -9000000000000]) (some (3, 1, 5)) (some (4, 1, 5)) (.next ([0,
      9000000000000], [225000000000, -9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([0,
      0], [900000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-795000000000],
      [9000000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next ([-870000000000], [9150000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1095000000000, 9000000000000], [9375000000000, 0])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1995000000000], [9375000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([-75000000000], [150000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-300000000000, 9000000000000], [375000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-225000000000, 9000000000000], [225000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5))
      (.terminal (some (0, 2, 5)) (some (0, 5, 5)) (some (0, 2, 5)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness33Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([1275000000000, 9000000000000], [720000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([1620000000000], [6105000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([375000000000], [1620000000000])
      (some (2, 0, 2)) (some (3, 0, 2)) (.next ([900000000000, 9000000000000], [8100000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [900000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-720000000000, 9000000000000],
      [1995000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-6105000000000, 9000000000000],
      [7725000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1620000000000],
      [1995000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-8100000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness34Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([4650000000000, 9000000000000], [300000000000,
      -9000000000000]) (some (0, 5, 2)) (some (0, 5, 3)) (.next ([4155000000000, 9000000000000],
      [720000000000, -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([420000000000],
      [75000000000]) (some (0, 5, 3)) (some (0, 5, 3)) fan34Owner1Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness34Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2550000000000, 9000000000000], [450000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([1650000000000], [1350000000000])
      (some (2, 0, 2)) (some (2, 0, 2)) (.next ([1350000000000], [5100000000000, -9000000000000])
      (some (2, 0, 2)) (some (2, 0, 2)) (.next ([900000000000, 9000000000000], [8100000000000,
      -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [900000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-450000000000, 9000000000000],
      [3000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-1350000000000], [3000000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-5100000000000, 9000000000000], [6450000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-8100000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness35Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([4650000000000, 9000000000000], [300000000000,
      -9000000000000]) (some (5, 1, 2)) (some (5, 1, 5)) (.next ([4155000000000, 9000000000000],
      [720000000000, -9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([420000000000],
      [75000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next ([3750000000000], [1200000000000])
      (some (5, 2, 5)) (some (5, 2, 5)) (.next ([2850000000000, -9000000000000], [1200000000000, 0])
      (some (5, 2, 5)) (some (5, 2, 5)) (.next ([3255000000000], [1620000000000]) (some (5, 2, 5))
      (some (5, 2, 5)) (.next ([2355000000000, -9000000000000], [1620000000000, 0]) (some (5, 2, 5))
      (some (5, 2, 5)) (.next ([4950000000000], [3900000000000]) (some (5, 2, 5)) (some (5, 2, 5))
      (.next ([4875000000000], [4395000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([900000000000, 9000000000000], [900000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2,
      5)) (.next ([900000000000, 9000000000000], [6750000000000, -9000000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([0], [900000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-300000000000, 9000000000000], [4950000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-720000000000, 9000000000000], [4875000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-75000000000], [495000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-1200000000000], [4950000000000]) (some (0, 2, 5)) (some (1, 2, 5)) (.next ([-1200000000000,
      0], [4050000000000, -9000000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-1620000000000], [4875000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-1620000000000,
      0], [3975000000000, -9000000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-3900000000000], [8850000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-4395000000000], [9270000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-900000000000,
      -9000000000000], [1800000000000, 18000000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-6750000000000, 9000000000000], [7650000000000, 0]) (some (1, 2, 5)) (some (1, 2, 5))
      (.terminal (some (1, 2, 5)) (some (1, 2, 5)) (some (1, 2, 5)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness36Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000], [375000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) fan36Owner2Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness37Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000], [375000000000]) (some (3, 0, 1))
      (some (4, 0, 1)) (.next ([5025000000000], [525000000000]) (some (4, 0, 1)) (some (4, 0, 1))
      (.next ([3225000000000], [900000000000]) (some (4, 0, 1)) (some (4, 0, 1))
      fan37Owner3Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness38Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([5025000000000], [525000000000]) (some (3, 0, 5))
      (some (4, 0, 5)) (.next ([3225000000000], [900000000000]) (some (4, 0, 5)) (some (4, 0, 5))
      (.next ([1500000000000], [900000000000]) (some (4, 0, 5)) (some (4, 0, 5))
      fan38Owner3Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness38Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000], [900000000000]) (some (3, 0, 4))
      (some (3, 1, 4)) (.next ([5400000000000], [1650000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([2100000000000], [6150000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([900000000000], [2850000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([900000000000,
      9000000000000], [6150000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([900000000000,
      9000000000000], [7350000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0,
      9000000000000], [4500000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([0], [6150000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-900000000000],
      [5400000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1650000000000], [7050000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-6150000000000], [8250000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-2850000000000], [3750000000000]) (some (0, 1, 4)) (some (0, 4, 4))
      (.next ([-6150000000000], [7050000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([-7350000000000, 9000000000000], [8250000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([-4500000000000, 9000000000000], [4500000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 3)) (some (0, 4, 3)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness39Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000], [375000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([3975000000000], [375000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([5250000000000], [900000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([3000000000000], [525000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([2625000000000],
      [4875000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([1800000000000, 9000000000000],
      [3975000000000, -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([900000000000],
      [4875000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([1275000000000, 9000000000000],
      [7500000000000, -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([900000000000,
      9000000000000], [6150000000000, 0]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([375000000000],
      [8400000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([0, 9000000000000], [6150000000000,
      0]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([0], [900000000000]) (some (0, 5, 3)) (some (0,
      5, 3)) (.next ([-375000000000], [5250000000000]) (some (0, 5, 3)) (some (0, 5, 4)) (.next
      ([-375000000000], [4350000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next ([-900000000000],
      [6150000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next ([-525000000000], [3525000000000])
      (some (0, 5, 4)) (some (0, 5, 4)) (.next ([-4875000000000], [7500000000000]) (some (0, 5, 4))
      (some (0, 5, 4)) (.next ([-3975000000000, 9000000000000], [5775000000000, 0]) (some (0, 5, 4))
      (some (0, 5, 4)) (.next ([-4875000000000], [5775000000000]) (some (0, 5, 4)) (some (5, 5, 4))
      (.next ([-7500000000000, 9000000000000], [8775000000000, 0]) (some (5, 5, 4)) (some (5, 5, 4))
      (.next ([-6150000000000, 0], [7050000000000, 9000000000000]) (some (5, 3, 4)) (some (5, 3, 4))
      (.next ([-8400000000000], [8775000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next
      ([-6150000000000, 0], [6150000000000, 9000000000000]) (some (5, 3, 4)) (some (5, 3, 4))
      (.terminal (some (5, 3, 4)) (some (5, 3, 0)) (some (5, 3, 4)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness39Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([8400000000000], [225000000000]) (some (3, 0, 5))
      (some (4, 0, 5)) fan39Owner3Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness39Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([8625000000000], [600000000000]) (some (3, 0, 4))
      (some (3, 1, 4)) (.next ([4500000000000], [900000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([5400000000000], [1650000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([2475000000000], [6750000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([900000000000,
      9000000000000], [6150000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([300000000000],
      [3825000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([300000000000, 9000000000000],
      [8325000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0, 9000000000000],
      [4500000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [6150000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-600000000000], [9225000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-900000000000], [5400000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-1650000000000], [7050000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([-6750000000000], [9225000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-6150000000000], [7050000000000, 9000000000000]) (some (0, 1, 4)) (some (0, 4, 4)) (.next
      ([-3825000000000], [4125000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-8325000000000,
      9000000000000], [8625000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4500000000000,
      9000000000000], [4500000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.terminal (some (0, 4, 2))
      (some (0, 4, 3)) (some (0, 4, 3)))))))))))))))))))))


/-- Exact witnesses for the two subintervals of this exclusion. -/
@[expose] def splitWitness38Owner5 : ExclusionHint :=
    (.split (0) (1) (2) (200) (.witnessedFan (.next ([8250000000000],
      [750000000000]) (some (5, 0, 2)) (some (5, 1, 2)) (.next ([75000000000], [75000000000]) (some
      (5, 1, 2)) (some (5, 1, 2)) (.next ([375000000000], [825000000000]) (some (5, 1, 2)) (some (5,
      1, 2)) (.next ([225000000000], [900000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([1200000000000], [6870000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1125000000000],
      [7020000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([900000000000, 9000000000000],
      [7245000000000, 0]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([150000000000, 9000000000000],
      [8100000000000, -9000000000000]) (some (5, 1, 2)) (some (5, 1, 5)) (.next ([75000000000],
      [7800000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([0, 0], [900000000000,
      9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-750000000000], [9000000000000])
      (some (0, 1, 5)) (some (0, 2, 5)) (.next ([-75000000000], [150000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([-825000000000], [1200000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-900000000000], [1125000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-6870000000000], [8070000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-7020000000000], [8145000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7245000000000,
      0], [8145000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-8100000000000,
      9000000000000], [8250000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-7800000000000], [7875000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2,
      5)) (some (0, 2, 5)) (some (0, 2, 5))))))))))))))))))))))) (.witnessedFan (.next
      ([8250000000000], [750000000000]) (some (5, 0, 2)) (some (5, 1, 2)) fan38Owner5Part0)))

/-- Verify the two closed checks before composing the interval split. -/
theorem checkedSplit38_5 :
    ExclusionHint.check (model38.B 5 ++ [step38.q]) 9000000000000
      (model38.caps 5) (model38.ord 5) 12 splitWitness38Owner5 0 1 100 = true := by
  delta splitWitness38Owner5
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end ConwaySoifer.Simplified.Certificates.Sext100000110000
