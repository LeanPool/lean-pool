/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint170000180000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint1700001800004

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

namespace ConwaySoifer.Simplified.Certificates.Sint170000180000

open ConwaySoifer.Certificates

theorem checkedPair32_2 :
    pairCheck (model32.B 2 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_3 :
    pairCheck (model32.B 3 ++ [step32.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair32_4 :
    pairCheck (model32.B 4 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_5 :
    pairCheck (model32.B 5 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_7 :
    pairCheck (model32.B 7 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_8 :
    pairCheck (model32.B 8 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_9 :
    pairCheck (model32.B 9 ++ [step32.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints32 (owner : Fin 10) :
    (model32.insert step32).B owner = model33.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair33_0 :
    pairCheck (model33.B 0 ++ [step33.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair33_1 :
    pairCheck (model33.B 1 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair33_2 :
    pairCheck (model33.B 2 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_3 :
    pairCheck (model33.B 3 ++ [step33.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair33_6 :
    pairCheck (model33.B 6 ++ [step33.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair33_7 :
    pairCheck (model33.B 7 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_8 :
    pairCheck (model33.B 8 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_9 :
    pairCheck (model33.B 9 ++ [step33.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints33 (owner : Fin 10) :
    (model33.insert step33).B owner = model34.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair34_0 :
    pairCheck (model34.B 0 ++ [step34.q]) 9000000000000 5 6 0 1 100 12 = true := by
  rfl

theorem checkedPair34_1 :
    pairCheck (model34.B 1 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair34_2 :
    pairCheck (model34.B 2 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_3 :
    pairCheck (model34.B 3 ++ [step34.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair34_6 :
    pairCheck (model34.B 6 ++ [step34.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair34_7 :
    pairCheck (model34.B 7 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_8 :
    pairCheck (model34.B 8 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_9 :
    pairCheck (model34.B 9 ++ [step34.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints34 (owner : Fin 10) :
    (model34.insert step34).B owner = model35.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair35_1 :
    pairCheck (model35.B 1 ++ [step35.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair35_2 :
    pairCheck (model35.B 2 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_3 :
    pairCheck (model35.B 3 ++ [step35.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair35_6 :
    pairCheck (model35.B 6 ++ [step35.q]) 9000000000000 2 6 0 1 100 12 = true := by
  rfl

theorem checkedPair35_7 :
    pairCheck (model35.B 7 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_8 :
    pairCheck (model35.B 8 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_9 :
    pairCheck (model35.B 9 ++ [step35.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints35 (owner : Fin 10) :
    (model35.insert step35).B owner = model36.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair36_1 :
    pairCheck (model36.B 1 ++ [step36.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair36_4 :
    pairCheck (model36.B 4 ++ [step36.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair36_5 :
    pairCheck (model36.B 5 ++ [step36.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair36_6 :
    pairCheck (model36.B 6 ++ [step36.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair36_7 :
    pairCheck (model36.B 7 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_8 :
    pairCheck (model36.B 8 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_9 :
    pairCheck (model36.B 9 ++ [step36.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints36 (owner : Fin 10) :
    (model36.insert step36).B owner = model37.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair37_0 :
    pairCheck (model37.B 0 ++ [step37.q]) 9000000000000 5 6 0 1 100 12 = true := by
  rfl

theorem checkedPair37_1 :
    pairCheck (model37.B 1 ++ [step37.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair37_2 :
    pairCheck (model37.B 2 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_3 :
    pairCheck (model37.B 3 ++ [step37.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_7 :
    pairCheck (model37.B 7 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_8 :
    pairCheck (model37.B 8 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_9 :
    pairCheck (model37.B 9 ++ [step37.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints37 (owner : Fin 10) :
    (model37.insert step37).B owner = model38.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair38_4 :
    pairCheck (model38.B 4 ++ [step38.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair38_5 :
    pairCheck (model38.B 5 ++ [step38.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair38_6 :
    pairCheck (model38.B 6 ++ [step38.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair38_7 :
    pairCheck (model38.B 7 ++ [step38.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_8 :
    pairCheck (model38.B 8 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_9 :
    pairCheck (model38.B 9 ++ [step38.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints38 (owner : Fin 10) :
    (model38.insert step38).B owner = model39.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair39_0 :
    pairCheck (model39.B 0 ++ [step39.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair39_1 :
    pairCheck (model39.B 1 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair39_2 :
    pairCheck (model39.B 2 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_3 :
    pairCheck (model39.B 3 ++ [step39.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_4 :
    pairCheck (model39.B 4 ++ [step39.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_5 :
    pairCheck (model39.B 5 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair39_6 :
    pairCheck (model39.B 6 ++ [step39.q]) 9000000000000 4 6 0 1 100 12 = true := by
  rfl

theorem checkedPair39_7 :
    pairCheck (model39.B 7 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_8 :
    pairCheck (model39.B 8 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints39 (owner : Fin 10) :
    (model39.insert step39).B owner = model40.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness32Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4335000000000], [225000000000]) (some (5, 2, 6))
      (some (5, 2, 6)) (.next ([7620000000000], [495000000000]) (some (5, 2, 6)) (some (5, 2, 6))
      (.next ([6120000000000], [510000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
      ([4710000000000], [615000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([4335000000000],
      [1500000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([6450000000000], [3165000000000])
      (some (5, 2, 6)) (some (5, 2, 6)) (.next ([3450000000000], [2010000000000]) (some (5, 2, 6))
      (some (5, 2, 6)) (.next ([510000000000], [375000000000]) (some (5, 2, 6)) (some (5, 2, 6))
      (.next ([1500000000000], [1170000000000]) (some (5, 2, 6)) (some (5, 3, 6)) (.next
      ([900000000000], [885000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next ([375000000000],
      [390000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next ([1890000000000], [7500000000000])
      (some (0, 3, 6)) (some (0, 3, 6)) (.next ([1275000000000], [5730000000000]) (some (0, 3, 6))
      (some (0, 3, 6)) fan32Owner0Part0))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness33Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([4611000000000], [264000000000]) (some (3, 0, 2))
      (some (3, 4, 2)) (.next ([4875000000000], [510000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([5121000000000, 0], [1530000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([3345000000000, -9000000000000], [2040000000000, 9000000000000]) (some (3, 4, 2))
      (some (3, 4, 2)) (.next ([5121000000000], [3654000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([1221000000000], [4164000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [1530000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-264000000000],
      [4875000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-510000000000], [5385000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-1530000000000, -9000000000000], [6651000000000,
      9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-2040000000000, -9000000000000],
      [5385000000000, 0]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-3654000000000],
      [8775000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-4164000000000], [5385000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.terminal (some (0, 2, 3)) (some (0, 2, 3)) (some (0, 2,
      3)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness34Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000], [510000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([5346000000000, 0], [1530000000000, 9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([2970000000000, -9000000000000], [2040000000000, 9000000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([2460000000000], [1875000000000]) (some (4, 1, 2))
      (some (4, 1, 3)) (.next ([2625000000000], [4845000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([501000000000], [2124000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([1095000000000, -9000000000000], [6375000000000, 9000000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([336000000000], [4500000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0],
      [5346000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-510000000000], [5010000000000])
      (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-1530000000000, -9000000000000], [6876000000000,
      9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2040000000000, -9000000000000],
      [5010000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-1875000000000], [4335000000000])
      (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-4845000000000], [7470000000000]) (some (0, 2, 3))
      (some (0, 2, 4)) (.next ([-2124000000000], [2625000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-6375000000000, -9000000000000], [7470000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-4500000000000], [4836000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some
      (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness35Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([4335000000000], [225000000000]) (some (5, 6, 4))
      (some (5, 6, 4)) (.next ([6120000000000], [510000000000]) (some (5, 6, 4)) (some (5, 6, 4))
      (.next ([4710000000000], [615000000000]) (some (5, 6, 4)) (some (5, 6, 5)) (.next
      ([2505000000000], [390000000000]) (some (5, 6, 5)) (some (5, 6, 5)) (.next ([4335000000000],
      [1500000000000]) (some (5, 6, 5)) (some (5, 6, 5)) (.next ([3450000000000], [2010000000000])
      (some (5, 6, 5)) (some (5, 6, 5)) (.next ([510000000000], [375000000000]) (some (5, 6, 5))
      (some (5, 6, 5)) (.next ([1500000000000], [1170000000000]) (some (5, 6, 5)) (some (5, 6, 5))
      (.next ([900000000000], [885000000000]) (some (0, 6, 5)) (some (0, 6, 5)) (.next
      ([375000000000], [390000000000]) (some (0, 6, 5)) (some (0, 6, 5)) (.next ([3780000000000],
      [6120000000000]) (some (0, 6, 5)) (some (0, 6, 5)) (.next ([2280000000000], [4950000000000])
      (some (0, 6, 5)) (some (0, 6, 5)) (.next ([885000000000], [2895000000000]) (some (0, 6, 5))
      (some (6, 6, 5)) fan35Owner0Part0))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness35Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000], [510000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([5346000000000, 0], [1530000000000, 9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([5595000000000], [3405000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([2970000000000, -9000000000000], [2040000000000, 9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([4065000000000, -9000000000000], [4935000000000, 9000000000000])
      (some (4, 1, 2)) (some (4, 1, 3)) (.next ([1941000000000], [3654000000000]) (some (4, 1, 3))
      (some (4, 1, 3)) (.next ([1095000000000], [2895000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([336000000000], [4500000000000]) (some (0, 1, 3)) (some (0, 1, 4)) (.next ([0],
      [5346000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-510000000000], [5010000000000])
      (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-1530000000000, -9000000000000], [6876000000000,
      9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3405000000000], [9000000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2040000000000, -9000000000000], [5010000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-4935000000000, -9000000000000], [9000000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3654000000000], [5595000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-2895000000000], [3990000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-4500000000000], [4836000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some
      (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness36Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([3720000000000, -9000000000000], [0,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([7470000000000, -9000000000000],
      [1530000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([3750000000000,
      -9000000000000], [5250000000000, 0]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([1530000000000], [3720000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0],
      [1530000000000, 9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, -9000000000000],
      [3720000000000]) (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-1530000000000, -9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (3, 1, 2)) (.next ([-5250000000000, 0],
      [9000000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3720000000000],
      [5250000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness36Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([480000000000, -9000000000000], [30000000000,
      9000000000000]) (some (3, 0, 5)) (some (4, 0, 5)) (.next ([1500000000000], [510000000000])
      (some (4, 0, 5)) (some (4, 1, 5)) (.next ([5835000000000], [2010000000000]) (some (4, 1, 5))
      (some (4, 1, 5)) (.next ([2595000000000], [1125000000000]) (some (4, 1, 5)) (some (4, 1, 5))
      (.next ([2250000000000], [1224000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([3720000000000], [3750000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([2190000000000,
      -9000000000000], [5280000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([1710000000000], [5250000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([246000000000],
      [6000000000000]) (some (4, 1, 3)) (some (4, 5, 3)) (.next ([0], [1530000000000,
      9000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([-30000000000, -9000000000000],
      [510000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-510000000000], [2010000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2010000000000], [7845000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-1125000000000], [3720000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-1224000000000], [3474000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
      ([-3750000000000], [7470000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5280000000000,
      -9000000000000], [7470000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5250000000000],
      [6960000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-6000000000000], [6246000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.terminal (some (0, 5, 3)) (some (0, 5, 3)) (some (0, 5,
      3)))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness37Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([2625000000000, -9000000000000], [0,
      9000000000000]) (some (4, 0, 5)) (some (4, 1, 5)) fan37Owner4Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness37Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([1545000000000], [210000000000]) (some (6, 6, 3))
      (some (6, 6, 4)) fan37Owner6Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness38Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([7875000000000], [435000000000]) none none (.next
      ([7905000000000, 9000000000000], [915000000000, -9000000000000]) none none (.next
      ([6375000000000], [2445000000000]) none none (.next ([4845000000000, -9000000000000],
      [2445000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([2010000000000, 0],
      [1020000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([1530000000000,
      9000000000000], [1530000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([510000000000], [1500000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([30000000000,
      9000000000000], [480000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0,
      0], [1530000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-435000000000],
      [8310000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-915000000000, 9000000000000],
      [8820000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-2445000000000], [8820000000000])
      (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-2445000000000, 0], [7290000000000,
      -9000000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-1020000000000, -9000000000000],
      [3030000000000, 9000000000000]) (some (4, 2, 0)) (some (4, 2, 4)) (.next ([-1530000000000,
      -9000000000000], [3060000000000, 18000000000000]) (some (4, 2, 4)) (some (4, 2, 4)) (.next
      ([-1500000000000], [2010000000000]) (some (4, 2, 4)) (some (4, 2, 4)) (.next ([-480000000000,
      9000000000000], [510000000000]) (some (4, 2, 4)) (some (4, 2, 4)) (.terminal (some (4, 2, 4))
      none none)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness38Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([2445000000000], [180000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([7470000000000, -9000000000000], [1530000000000, 9000000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([4845000000000, -9000000000000], [2445000000000, 0])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([915000000000, -9000000000000], [1710000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0], [1530000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([-180000000000], [2625000000000])
      (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-1530000000000, -9000000000000], [9000000000000,
      0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2445000000000, 0], [7290000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1710000000000, -9000000000000],
      [2625000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness38Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([2625000000000], [210000000000]) (some (3, 0, 5))
      (some (4, 0, 5)) fan38Owner3Part0))

end ConwaySoifer.Simplified.Certificates.Sint170000180000
