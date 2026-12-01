/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint110000120000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint1100001200003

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

namespace ConwaySoifer.Simplified.Certificates.Sint110000120000

open ConwaySoifer.Certificates

theorem checkedPair24_2 :
    pairCheck (model24.B 2 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_3 :
    pairCheck (model24.B 3 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_4 :
    pairCheck (model24.B 4 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_5 :
    pairCheck (model24.B 5 ++ [step24.q]) 9000000000000 0 5 0 1 100 12 = true := by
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

theorem checkedPair25_0 :
    pairCheck (model25.B 0 ++ [step25.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair25_1 :
    pairCheck (model25.B 1 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_2 :
    pairCheck (model25.B 2 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_3 :
    pairCheck (model25.B 3 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_4 :
    pairCheck (model25.B 4 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_5 :
    pairCheck (model25.B 5 ++ [step25.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair25_7 :
    pairCheck (model25.B 7 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_8 :
    pairCheck (model25.B 8 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints25 (owner : Fin 10) :
    (model25.insert step25).B owner = model26.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair26_2 :
    pairCheck (model26.B 2 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_3 :
    pairCheck (model26.B 3 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_4 :
    pairCheck (model26.B 4 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_5 :
    pairCheck (model26.B 5 ++ [step26.q]) 9000000000000 0 5 0 1 100 12 = true := by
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

theorem checkedPair27_0 :
    pairCheck (model27.B 0 ++ [step27.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair27_1 :
    pairCheck (model27.B 1 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_2 :
    pairCheck (model27.B 2 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_3 :
    pairCheck (model27.B 3 ++ [step27.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_6 :
    pairCheck (model27.B 6 ++ [step27.q]) 9000000000000 0 5 0 1 100 12 = true := by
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

theorem checkedPair28_4 :
    pairCheck (model28.B 4 ++ [step28.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair28_5 :
    pairCheck (model28.B 5 ++ [step28.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair28_6 :
    pairCheck (model28.B 6 ++ [step28.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair28_7 :
    pairCheck (model28.B 7 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_8 :
    pairCheck (model28.B 8 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_9 :
    pairCheck (model28.B 9 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints28 (owner : Fin 10) :
    (model28.insert step28).B owner = model29.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair29_1 :
    pairCheck (model29.B 1 ++ [step29.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair29_4 :
    pairCheck (model29.B 4 ++ [step29.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair29_5 :
    pairCheck (model29.B 5 ++ [step29.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair29_6 :
    pairCheck (model29.B 6 ++ [step29.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair29_7 :
    pairCheck (model29.B 7 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_8 :
    pairCheck (model29.B 8 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_9 :
    pairCheck (model29.B 9 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints29 (owner : Fin 10) :
    (model29.insert step29).B owner = model30.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair30_4 :
    pairCheck (model30.B 4 ++ [step30.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair30_5 :
    pairCheck (model30.B 5 ++ [step30.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair30_6 :
    pairCheck (model30.B 6 ++ [step30.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair30_7 :
    pairCheck (model30.B 7 ++ [step30.q]) 9000000000000 1 3 0 1 100 12 = true := by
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
    pairCheck (model31.B 0 ++ [step31.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair31_1 :
    pairCheck (model31.B 1 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_2 :
    pairCheck (model31.B 2 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_3 :
    pairCheck (model31.B 3 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_4 :
    pairCheck (model31.B 4 ++ [step31.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair31_7 :
    pairCheck (model31.B 7 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_8 :
    pairCheck (model31.B 8 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints31 (owner : Fin 10) :
    (model31.insert step31).B owner = model32.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness24Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5875800000000, 5280000000000], [39600000000,
      -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([5540400000000, 2640000000000],
      [109200000000, -5280000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([5830800000000,
      5280000000000], [399600000000, -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
      ([5300400000000, 2640000000000], [409200000000, -5280000000000]) (some (7, 2, 8)) (some (7, 2,
      8)) (.next ([4790400000000, 2640000000000], [409200000000, -5280000000000]) (some (7, 2, 8))
      (some (7, 2, 8)) (.next ([5585400000000, 2640000000000], [620400000000, 2640000000000]) (some
      (7, 2, 8)) (some (7, 2, 8)) (.next ([5590800000000, 5280000000000], [699600000000,
      -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([5080800000000, 5280000000000],
      [699600000000, -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([315000000000],
      [45000000000]) (some (7, 2, 8)) (some (7, 2, 8)) fan24Owner0Part1))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness24Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([7515000000000], [750000000000]) (some (5, 1, 3))
      (some (5, 1, 4)) (.next ([6525000000000, -9000000000000], [750000000000]) (some (5, 1, 4))
      (some (5, 1, 4)) (.next ([2070000000000], [240000000000, 9000000000000]) (some (5, 1, 4))
      (some (5, 1, 5)) (.next ([1875000000000], [495000000000]) (some (5, 1, 5)) (some (5, 1, 5))
      (.next ([825000000000], [300000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next
      ([990000000000, 9000000000000], [990000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 2,
      5)) (.next ([750000000000], [1320000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([495000000000, 9000000000000], [1380000000000, -9000000000000]) (some (5, 2, 5)) (some (5, 2,
      5)) (.next ([1620000000000], [6390000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([1320000000000], [7515000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([240000000000,
      9000000000000], [8265000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-750000000000],
      [8265000000000]) (some (0, 2, 5)) (some (0, 3, 5)) (.next ([-750000000000], [7275000000000,
      -9000000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-240000000000, -9000000000000],
      [2310000000000, 9000000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-495000000000],
      [2370000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-300000000000], [1125000000000])
      (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-990000000000, -9000000000000], [1980000000000,
      18000000000000]) (some (0, 3, 5)) (some (1, 3, 5)) (.next ([-1320000000000], [2070000000000])
      (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-1380000000000, 9000000000000], [1875000000000])
      (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-6390000000000], [8010000000000]) (some (1, 3, 5))
      (some (1, 3, 5)) (.next ([-7515000000000], [8835000000000]) (some (1, 3, 5)) (some (1, 3, 5))
      (.next ([-8265000000000, 0], [8505000000000, 9000000000000]) (some (1, 3, 5)) (some (1, 3, 5))
      (.terminal (some (1, 3, 5)) (some (1, 3, 5)) (some (1, 3, 5)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness25Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2070000000000], [240000000000, 9000000000000])
      (some (0, 5, 3)) (some (0, 5, 4)) (.next ([6180000000000, -9000000000000], [990000000000,
      9000000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next ([1875000000000], [495000000000])
      (some (0, 5, 4)) (some (0, 5, 4)) (.next ([5850000000000], [2070000000000]) (some (0, 5, 4))
      (some (0, 5, 4)) (.next ([6675000000000], [2370000000000]) (some (0, 5, 4)) (some (0, 5, 4))
      (.next ([825000000000], [300000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([990000000000, 9000000000000], [990000000000, 9000000000000]) (some (0, 5, 4)) (some (0, 5,
      4)) (.next ([750000000000], [1320000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([495000000000, 9000000000000], [1380000000000, -9000000000000]) (some (0, 5, 4)) (some (0, 5,
      4)) (.next ([0, 0], [990000000000, 9000000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([-240000000000, -9000000000000], [2310000000000, 9000000000000]) (some (0, 5, 4)) (some (0,
      5, 4)) (.next ([-990000000000, -9000000000000], [7170000000000]) (some (0, 5, 4)) (some (0, 5,
      4)) (.next ([-495000000000], [2370000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([-2070000000000], [7920000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([-2370000000000], [9045000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next ([-300000000000],
      [1125000000000]) (some (0, 5, 4)) (some (5, 5, 4)) (.next ([-990000000000, -9000000000000],
      [1980000000000, 18000000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-1320000000000],
      [2070000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-1380000000000, 9000000000000],
      [1875000000000]) (some (5, 5, 4)) (some (5, 5, 0)) (.terminal (some (5, 5, 0)) (some (5, 3,
      0)) (some (5, 5, 0)))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness26Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([5875800000000, 5280000000000], [39600000000,
      -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([5540400000000, 2640000000000],
      [109200000000, -5280000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([5830800000000,
      5280000000000], [399600000000, -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
      ([5300400000000, 2640000000000], [409200000000, -5280000000000]) (some (7, 2, 8)) (some (7, 2,
      8)) (.next ([4790400000000, 2640000000000], [409200000000, -5280000000000]) (some (7, 2, 8))
      (some (7, 2, 8)) (.next ([5585400000000, 2640000000000], [620400000000, 2640000000000]) (some
      (7, 2, 8)) (some (7, 2, 8)) (.next ([5590800000000, 5280000000000], [699600000000,
      -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([5080800000000, 5280000000000],
      [699600000000, -2640000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([315000000000],
      [45000000000]) (some (7, 2, 8)) (some (7, 2, 8)) fan26Owner0Part1))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness27Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6000000000000, 0], [990000000000,
      9000000000000]) (some (5, 0, 2)) (some (5, 1, 2)) (.next ([4140000000000], [900000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([4260000000000], [990000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) fan27Owner5Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness28Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([1485000000000, 0], [240000000000,
      9000000000000]) (some (4, 4, 2)) (some (4, 4, 3)) (.next ([525000000000], [225000000000])
      (some (4, 4, 3)) (some (4, 4, 3)) (.next ([6375000000000], [3615000000000]) (some (4, 4, 3))
      (some (4, 4, 3)) (.next ([5850000000000], [3390000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([1260000000000, 0], [990000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([5115000000000], [4875000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([750000000000], [735000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([4125000000000,
      -9000000000000], [4875000000000, 0]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-240000000000,
      -9000000000000], [1725000000000, 9000000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next
      ([-225000000000], [750000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-3615000000000],
      [9990000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-3390000000000], [9240000000000])
      (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-990000000000, -9000000000000], [2250000000000,
      9000000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-4875000000000], [9990000000000])
      (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-735000000000], [1485000000000]) (some (4, 2, 0))
      (some (4, 2, 0)) (.next ([-4875000000000, 0], [9000000000000, -9000000000000]) (some (4, 2,
      0)) (some (4, 2, 0)) (.terminal (some (4, 2, 0)) (some (4, 2, 4)) (some (4, 2,
      4)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness28Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([3885000000000, -9000000000000], [0,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([4125000000000,
      -9000000000000], [4875000000000, 0]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([990000000000],
      [3885000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, -9000000000000],
      [3885000000000]) (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-990000000000, -9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (3, 1, 2)) (.next ([-4875000000000, 0],
      [9000000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3885000000000],
      [4875000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([2625000000000, -9000000000000], [0,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([5385000000000,
      -9000000000000], [3615000000000, 0]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([990000000000],
      [2625000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, -9000000000000],
      [2625000000000]) (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-990000000000, -9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (3, 1, 2)) (.next ([-3615000000000, 0],
      [9000000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2625000000000],
      [3615000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness29Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([375000000000, -9000000000000], [0,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([990000000000], [375000000000])
      (some (3, 0, 4)) (some (3, 1, 4)) (.next ([1740000000000], [885000000000]) (some (3, 1, 4))
      (some (3, 1, 4)) (.next ([2625000000000], [5385000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([1635000000000, -9000000000000], [6375000000000, 9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1260000000000], [6375000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([0], [990000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 4, 2)) (.next ([0,
      -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000],
      [1365000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-885000000000], [2625000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5385000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-6375000000000, -9000000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-6375000000000], [7635000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness30Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([7578000000000], [297000000000]) none none (.next
      ([8103000000000], [522000000000]) none none (.next ([1485000000000, 0], [240000000000,
      9000000000000]) none none (.next ([6843000000000], [1782000000000]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([5853000000000, -9000000000000], [1782000000000, 0]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([525000000000], [225000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([1260000000000, 0], [990000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next
      ([750000000000], [735000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-297000000000],
      [7875000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-522000000000], [8625000000000])
      (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-240000000000, -9000000000000], [1725000000000,
      9000000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-1782000000000], [8625000000000])
      (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-1782000000000, 0], [7635000000000,
      -9000000000000]) (some (4, 2, 0)) (some (4, 2, 0)) (.next ([-225000000000], [750000000000])
      (some (4, 2, 0)) (some (4, 2, 4)) (.next ([-990000000000, -9000000000000], [2250000000000,
      9000000000000]) (some (4, 2, 4)) (some (4, 2, 4)) (.next ([-735000000000], [1485000000000])
      (some (4, 2, 4)) (some (4, 2, 4)) (.terminal (some (4, 2, 4)) none none)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness30Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([8010000000000, -9000000000000], [990000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([1782000000000], [375000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([5853000000000, -9000000000000], [1782000000000, 0])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([792000000000, -9000000000000], [1365000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([-990000000000, -9000000000000],
      [9000000000000, 0]) (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-375000000000],
      [2157000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1782000000000, 0],
      [7635000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1365000000000,
      -9000000000000], [2157000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness30Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([2157000000000], [93000000000]) (some (2, 0, 4))
      (some (3, 0, 4)) (.next ([7125000000000], [990000000000, 9000000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([6750000000000], [1365000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([990000000000], [375000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([2157000000000], [7218000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([1167000000000,
      -9000000000000], [8208000000000, 9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([792000000000], [8208000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [990000000000, 9000000000000]) (some (3, 1, 4)) (some (3, 4, 4)) (.next ([-93000000000],
      [2250000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-990000000000, -9000000000000],
      [8115000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1365000000000],
      [8115000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [1365000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-7218000000000], [9375000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-8208000000000, -9000000000000], [9375000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-8208000000000], [9000000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness31Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([8970000000000], [30000000000]) (some (0, 0, 5))
      (some (0, 1, 5)) (.next ([2970000000000], [30000000000]) (some (0, 1, 5)) (some (0, 1, 5))
      (.next ([6000000000000, 0], [990000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 5, 5))
      fan31Owner5Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness31Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([2070000000000], [240000000000, 9000000000000])
      (some (0, 5, 3)) (some (0, 5, 4)) (.next ([1875000000000], [495000000000]) (some (0, 5, 4))
      (some (0, 5, 4)) (.next ([825000000000], [300000000000]) (some (0, 5, 4)) (some (0, 5, 4))
      (.next ([6000000000000], [2970000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([5010000000000, -9000000000000], [2970000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([6000000000000], [3960000000000, 9000000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([3930000000000], [3720000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next ([990000000000,
      9000000000000], [990000000000, 9000000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([3630000000000], [4845000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next ([750000000000],
      [1320000000000]) (some (0, 5, 4)) (some (5, 5, 4)) (.next ([495000000000, 9000000000000],
      [1380000000000, -9000000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-240000000000,
      -9000000000000], [2310000000000, 9000000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next
      ([-495000000000], [2370000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-300000000000],
      [1125000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-2970000000000], [8970000000000])
      (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-2970000000000, 0], [7980000000000,
      -9000000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-3960000000000, -9000000000000],
      [9960000000000, 9000000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-3720000000000],
      [7650000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-990000000000, -9000000000000],
      [1980000000000, 18000000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-4845000000000],
      [8475000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-1320000000000], [2070000000000])
      (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-1380000000000, 9000000000000], [1875000000000])
      (some (5, 3, 4)) (some (5, 3, 0)) (.terminal (some (5, 3, 0)) (some (5, 3, 0)) (some (5, 3,
      0)))))))))))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Sint110000120000
