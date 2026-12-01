/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext110000120000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext1100001200003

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

namespace ConwaySoifer.Simplified.Certificates.Sext110000120000

open ConwaySoifer.Certificates

theorem checkedPair24_0 :
    pairCheck (model24.B 0 ++ [step24.q]) 9000000000000 2 9 0 1 100 12 = true := by
  rfl

theorem checkedPair24_3 :
    pairCheck (model24.B 3 ++ [step24.q]) 9000000000000 1 6 0 1 100 12 = true := by
  rfl

theorem checkedPair24_4 :
    pairCheck (model24.B 4 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_5 :
    pairCheck (model24.B 5 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_6 :
    pairCheck (model24.B 6 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_7 :
    pairCheck (model24.B 7 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_8 :
    pairCheck (model24.B 8 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_9 :
    pairCheck (model24.B 9 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints24 (owner : Fin 10) :
    (model24.insert step24).B owner = model25.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair25_2 :
    pairCheck (model25.B 2 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_3 :
    pairCheck (model25.B 3 ++ [step25.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair25_4 :
    pairCheck (model25.B 4 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_7 :
    pairCheck (model25.B 7 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_8 :
    pairCheck (model25.B 8 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_9 :
    pairCheck (model25.B 9 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints25 (owner : Fin 10) :
    (model25.insert step25).B owner = model26.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair26_2 :
    pairCheck (model26.B 2 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_3 :
    pairCheck (model26.B 3 ++ [step26.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair26_4 :
    pairCheck (model26.B 4 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_7 :
    pairCheck (model26.B 7 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_8 :
    pairCheck (model26.B 8 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_9 :
    pairCheck (model26.B 9 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints26 (owner : Fin 10) :
    (model26.insert step26).B owner = model27.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair27_2 :
    pairCheck (model27.B 2 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_3 :
    pairCheck (model27.B 3 ++ [step27.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair27_4 :
    pairCheck (model27.B 4 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_7 :
    pairCheck (model27.B 7 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_8 :
    pairCheck (model27.B 8 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_9 :
    pairCheck (model27.B 9 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints27 (owner : Fin 10) :
    (model27.insert step27).B owner = model28.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair28_0 :
    pairCheck (model28.B 0 ++ [step28.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair28_1 :
    pairCheck (model28.B 1 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_2 :
    pairCheck (model28.B 2 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_4 :
    pairCheck (model28.B 4 ++ [step28.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_5 :
    pairCheck (model28.B 5 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_6 :
    pairCheck (model28.B 6 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_7 :
    pairCheck (model28.B 7 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_9 :
    pairCheck (model28.B 9 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints28 (owner : Fin 10) :
    (model28.insert step28).B owner = model29.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair29_0 :
    pairCheck (model29.B 0 ++ [step29.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair29_1 :
    pairCheck (model29.B 1 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_2 :
    pairCheck (model29.B 2 ++ [step29.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair29_5 :
    pairCheck (model29.B 5 ++ [step29.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair29_6 :
    pairCheck (model29.B 6 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_7 :
    pairCheck (model29.B 7 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_9 :
    pairCheck (model29.B 9 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints29 (owner : Fin 10) :
    (model29.insert step29).B owner = model30.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair30_0 :
    pairCheck (model30.B 0 ++ [step30.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair30_1 :
    pairCheck (model30.B 1 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_4 :
    pairCheck (model30.B 4 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_5 :
    pairCheck (model30.B 5 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_6 :
    pairCheck (model30.B 6 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_7 :
    pairCheck (model30.B 7 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_8 :
    pairCheck (model30.B 8 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_9 :
    pairCheck (model30.B 9 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints30 (owner : Fin 10) :
    (model30.insert step30).B owner = model31.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair31_0 :
    pairCheck (model31.B 0 ++ [step31.q]) 9000000000000 3 8 0 1 100 12 = true := by
  rfl

theorem checkedPair31_1 :
    pairCheck (model31.B 1 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_4 :
    pairCheck (model31.B 4 ++ [step31.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_5 :
    pairCheck (model31.B 5 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_6 :
    pairCheck (model31.B 6 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_7 :
    pairCheck (model31.B 7 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_8 :
    pairCheck (model31.B 8 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_9 :
    pairCheck (model31.B 9 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints31 (owner : Fin 10) :
    (model31.insert step31).B owner = model32.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness24Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([6930000000000, 9000000000000], [2835000000000,
      -9000000000000]) (some (3, 3, 1)) (some (3, 3, 2)) (.next ([5940000000000], [3825000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([4950000000000, -9000000000000], [3825000000000, 0])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2835000000000, 9000000000000],
      [9765000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-3825000000000], [9765000000000])
      (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-3825000000000, 0], [8775000000000,
      -9000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-990000000000, -9000000000000],
      [1980000000000, 18000000000000]) (some (3, 1, 0)) (some (3, 1, 3)) (.terminal (some (3, 1, 3))
      (some (3, 1, 3)) (some (3, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000], [4125000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([4875000000000], [5115000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3885000000000, -9000000000000], [6105000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-4125000000000, 9000000000000],
      [9000000000000, -9000000000000]) (some (3, 3, 0)) (some (3, 3, 0)) (.next ([-990000000000,
      -9000000000000], [1980000000000, 18000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next
      ([-5115000000000], [9990000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-6105000000000,
      -9000000000000], [9990000000000, 0]) (some (3, 1, 0)) (some (3, 1, 0)) (.terminal (some (3, 1,
      0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([5115000000000], [2520000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([5115000000000, 9000000000000], [2895000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([4125000000000], [3885000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([375000000000], [990000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([885000000000], [3000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([1365000000000], [6750000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next ([990000000000,
      9000000000000], [7125000000000, 0]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (3, 1, 4)) (some (0, 1, 4)) (.next ([-2520000000000],
      [7635000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-2895000000000, 9000000000000],
      [8010000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3885000000000],
      [8010000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-990000000000], [1365000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3000000000000], [3885000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-6750000000000], [8115000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-7125000000000, 0], [8115000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([3885000000000], [990000000000]) (some (2, 0, 1))
      (some (2, 0, 2)) (.next ([4875000000000], [4125000000000, -9000000000000]) (some (2, 0, 2))
      (some (2, 0, 2)) (.next ([990000000000, 9000000000000], [8010000000000, -9000000000000]) (some
      (2, 0, 2)) (some (3, 0, 2)) (.next ([0, 9000000000000], [3885000000000, -9000000000000]) (some
      (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([-990000000000], [4875000000000]) (some (3, 0, 2)) (some (3, 1, 2))
      (.next ([-4125000000000, 9000000000000], [9000000000000, -9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-8010000000000, 9000000000000], [9000000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-3885000000000, 9000000000000], [3885000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness26Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([3615000000000], [5385000000000,
      -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3615000000000], [6375000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([2625000000000, -9000000000000], [7365000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-990000000000, -9000000000000],
      [1980000000000, 18000000000000]) (some (3, 3, 0)) (some (3, 3, 0)) (.next ([-5385000000000,
      9000000000000], [9000000000000, -9000000000000]) (some (3, 3, 0)) (some (3, 3, 0)) (.next
      ([-6375000000000], [9990000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-7365000000000,
      -9000000000000], [9990000000000, 0]) (some (3, 1, 0)) (some (3, 1, 0)) (.terminal (some (3, 1,
      0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness26Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6375000000000], [1260000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([6375000000000, 9000000000000], [1635000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([5385000000000], [2625000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([885000000000], [1740000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([375000000000], [990000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next
      ([1365000000000], [6750000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([990000000000,
      9000000000000], [7125000000000, 0]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (3, 1, 4)) (some (0, 1, 4)) (.next ([-1260000000000],
      [7635000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-1635000000000, 9000000000000],
      [8010000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2625000000000],
      [8010000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1740000000000], [2625000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-990000000000], [1365000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-6750000000000], [8115000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-7125000000000, 0], [8115000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness26Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2625000000000], [990000000000]) (some (2, 0, 1))
      (some (2, 0, 2)) (.next ([3615000000000], [5385000000000, -9000000000000]) (some (2, 0, 2))
      (some (2, 0, 2)) (.next ([990000000000, 9000000000000], [8010000000000, -9000000000000]) (some
      (2, 0, 2)) (some (3, 0, 2)) (.next ([0, 9000000000000], [2625000000000, -9000000000000]) (some
      (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([-990000000000], [3615000000000]) (some (3, 0, 2)) (some (3, 1, 2))
      (.next ([-5385000000000, 9000000000000], [9000000000000, -9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-8010000000000, 9000000000000], [9000000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-2625000000000, 9000000000000], [2625000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2955000000000], [5385000000000,
      -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([2955000000000], [6375000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([1965000000000, -9000000000000], [7365000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [990000000000, 9000000000000]) none none
      (.next ([-990000000000, -9000000000000], [1980000000000, 18000000000000]) (some (3, 3, 0))
      (some (3, 3, 0)) (.next ([-5385000000000, 9000000000000], [8340000000000, -9000000000000])
      (some (3, 3, 0)) (some (3, 3, 0)) (.next ([-6375000000000], [9330000000000]) (some (3, 1, 0))
      (some (3, 1, 0)) (.next ([-7365000000000, -9000000000000], [9330000000000, 0]) (some (3, 1,
      0)) (some (3, 1, 0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([7035000000000], [1260000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([7035000000000, 9000000000000], [1635000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([6045000000000], [2625000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1545000000000], [1080000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([375000000000], [990000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next
      ([1365000000000], [6750000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([990000000000,
      9000000000000], [7125000000000, 0]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (3, 1, 4)) (some (0, 1, 4)) (.next ([-1260000000000],
      [8295000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-1635000000000, 9000000000000],
      [8670000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2625000000000],
      [8670000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1080000000000], [2625000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-990000000000], [1365000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-6750000000000], [8115000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-7125000000000, 0], [8115000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2625000000000], [330000000000]) (some (2, 0, 1))
      (some (2, 0, 2)) (.next ([2955000000000], [5385000000000, -9000000000000]) (some (2, 0, 2))
      (some (2, 0, 2)) (.next ([660000000000, 9000000000000], [1965000000000, -9000000000000]) (some
      (2, 0, 2)) (some (3, 0, 2)) (.next ([990000000000, 9000000000000], [8010000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-330000000000], [2955000000000])
      (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-5385000000000, 9000000000000], [8340000000000,
      -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1965000000000, 9000000000000],
      [2625000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-8010000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([4260000000000], [1740000000000]) (some (4, 0,
      1)) (some (4, 1, 1)) (.next ([3000000000000], [1260000000000]) (some (4, 1, 1)) (some (4, 1,
      2)) (.next ([3000000000000], [6000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([990000000000, 9000000000000], [3270000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([990000000000, 9000000000000], [6000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([0], [6000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-1740000000000],
      [6000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1260000000000], [4260000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6000000000000], [9000000000000]) (some (0, 1, 2))
      (some (0, 1, 4)) (.next ([-3270000000000, 9000000000000], [4260000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-6000000000000], [6990000000000, 9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.terminal (some (0, 1, 4)) (some (0, 1, 4)) (some (0, 1, 4)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([6000000000000], [3000000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([2955000000000], [3045000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([45000000000], [3000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0],
      [5955000000000]) (some (0, 1, 2)) (some (0, 3, 2)) (.next ([-3000000000000], [9000000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-3045000000000], [6000000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([-3000000000000], [3045000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.terminal (some (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness30Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4620000000000], [420000000000]) (some (3, 0, 1))
      (some (4, 0, 1)) (.next ([4710000000000], [540000000000]) (some (4, 0, 1)) (some (4, 0, 1))
      (.next ([4260000000000], [750000000000]) (some (4, 0, 1)) (some (4, 0, 5)) (.next
      ([4140000000000], [960000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([90000000000],
      [120000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([1980000000000, 9000000000000],
      [3270000000000, -9000000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([1890000000000,
      9000000000000], [3150000000000, -9000000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next
      ([990000000000], [4260000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([900000000000],
      [4140000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([990000000000, 9000000000000],
      [6000000000000]) (some (4, 0, 5)) (some (4, 0, 5)) (.next ([0], [6000000000000]) (some (4, 0,
      5)) (some (4, 0, 5)) (.next ([-420000000000], [5040000000000]) (some (0, 0, 5)) (some (0, 0,
      5)) (.next ([-540000000000], [5250000000000]) (some (0, 0, 5)) (some (0, 0, 5)) (.next
      ([-750000000000], [5010000000000]) (some (0, 0, 5)) (some (0, 0, 5)) (.next ([-960000000000],
      [5100000000000]) (some (0, 0, 5)) (some (0, 1, 5)) (.next ([-120000000000], [210000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3270000000000, 9000000000000], [5250000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3150000000000, 9000000000000], [5040000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-4260000000000], [5250000000000]) (some (0, 1, 5))
      (some (0, 1, 5)) (.next ([-4140000000000], [5040000000000]) (some (0, 1, 5)) (some (0, 1, 5))
      (.next ([-6000000000000, 0], [6990000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 1, 5))
      (.terminal (some (0, 1, 5)) (some (0, 1, 3)) (some (0, 1, 5)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness31Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([4215000000000], [780000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([3060000000000], [1455000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([3735000000000], [1935000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([5490000000000, 9000000000000], [4005000000000, -9000000000000]) (some (0, 4, 2)) (some (0,
      4, 2)) (.next ([4500000000000], [4995000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([765000000000], [3060000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([990000000000,
      9000000000000], [5280000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0],
      [5280000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-780000000000], [4995000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-1455000000000], [4515000000000]) (some (0, 4, 3))
      (some (4, 4, 3)) (.next ([-1935000000000], [5670000000000]) (some (4, 4, 3)) (some (4, 4, 3))
      (.next ([-4005000000000, 9000000000000], [9495000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-4995000000000], [9495000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-3060000000000], [3825000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-5280000000000,
      0], [6270000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.terminal (some (4, 2,
      3)) (some (4, 2, 0)) (some (4, 2, 3)))))))))))))))))))


/-- Exact witnesses for the two subintervals of this exclusion. -/
@[expose] def splitWitness28Owner3 : ExclusionHint :=
    (.split (0) (206) (1107) (110700) (.witnessedFan (.next ([4260000000000,
      -9000000000000], [0, 9000000000000]) (some (4, 1, 2)) (some (6, 1, 2)) (.next ([4050000000000,
      -9000000000000], [90000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([3600000000000], [285000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([4875000000000],
      [660000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3480000000000], [495000000000])
      (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3885000000000, -9000000000000], [660000000000])
      (some (6, 1, 2)) (some (6, 1, 2)) (.next ([5250000000000], [2055000000000]) (some (6, 1, 2))
      (some (6, 1, 2)) (.next ([5040000000000], [2145000000000]) (some (6, 1, 2)) (some (6, 1, 2))
      (.next ([990000000000, 9000000000000], [990000000000, 9000000000000]) (some (6, 1, 2)) (some
      (6, 1, 2)) (.next ([90000000000], [120000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([1980000000000, 9000000000000], [3270000000000, -9000000000000]) (some (6, 1, 2)) (some (6,
      1, 3)) fan28Owner3Part0)))))))))))) (.witnessedFan (.next ([4260000000000, -9000000000000],
      [0, 9000000000000]) (some (4, 1, 2)) (some (6, 1, 2)) (.next ([4050000000000, -9000000000000],
      [90000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3600000000000],
      [285000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([4875000000000], [660000000000])
      (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3480000000000], [495000000000]) (some (6, 1, 2))
      (some (6, 1, 2)) (.next ([3885000000000, -9000000000000], [660000000000]) (some (6, 1, 2))
      (some (6, 1, 2)) (.next ([5250000000000], [2055000000000]) (some (6, 1, 2)) (some (6, 1, 2))
      (.next ([5040000000000], [2145000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([990000000000, 9000000000000], [990000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1,
      2)) (.next ([90000000000], [120000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([1980000000000, 9000000000000], [3270000000000, -9000000000000]) (some (6, 1, 2)) (some (6,
      1, 3)) fan28Owner3Part1)))))))))))))

/-- Verify the two closed checks before composing the interval split. -/
theorem checkedSplit28_3 :
    ExclusionHint.check (model28.B 3 ++ [step28.q]) 9000000000000
      (model28.caps 3) (model28.ord 3) 12 splitWitness28Owner3 0 1 100 = true := by
  delta splitWitness28Owner3
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end ConwaySoifer.Simplified.Certificates.Sext110000120000
