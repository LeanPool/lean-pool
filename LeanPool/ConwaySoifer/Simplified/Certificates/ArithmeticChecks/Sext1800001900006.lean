/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext180000190000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext1800001900006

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

namespace ConwaySoifer.Simplified.Certificates.Sext180000190000

open ConwaySoifer.Certificates

theorem checkedPair48_0 :
    pairCheck (model48.B 0 ++ [step48.q]) 9000000000000 2 12 0 1 100 12 = true := by
  rfl

theorem checkedPair48_1 :
    pairCheck (model48.B 1 ++ [step48.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair48_4 :
    pairCheck (model48.B 4 ++ [step48.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair48_5 :
    pairCheck (model48.B 5 ++ [step48.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair48_6 :
    pairCheck (model48.B 6 ++ [step48.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair48_7 :
    pairCheck (model48.B 7 ++ [step48.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair48_8 :
    pairCheck (model48.B 8 ++ [step48.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair48_9 :
    pairCheck (model48.B 9 ++ [step48.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints48 (owner : Fin 10) :
    (model48.insert step48).B owner = model49.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair49_1 :
    pairCheck (model49.B 1 ++ [step49.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair49_2 :
    pairCheck (model49.B 2 ++ [step49.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair49_6 :
    pairCheck (model49.B 6 ++ [step49.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair49_7 :
    pairCheck (model49.B 7 ++ [step49.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair49_8 :
    pairCheck (model49.B 8 ++ [step49.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair49_9 :
    pairCheck (model49.B 9 ++ [step49.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints49 (owner : Fin 10) :
    (model49.insert step49).B owner = model50.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair50_1 :
    pairCheck (model50.B 1 ++ [step50.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair50_2 :
    pairCheck (model50.B 2 ++ [step50.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair50_6 :
    pairCheck (model50.B 6 ++ [step50.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair50_7 :
    pairCheck (model50.B 7 ++ [step50.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair50_8 :
    pairCheck (model50.B 8 ++ [step50.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair50_9 :
    pairCheck (model50.B 9 ++ [step50.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints50 (owner : Fin 10) :
    (model50.insert step50).B owner = model51.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair51_3 :
    pairCheck (model51.B 3 ++ [step51.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair51_4 :
    pairCheck (model51.B 4 ++ [step51.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair51_5 :
    pairCheck (model51.B 5 ++ [step51.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair51_6 :
    pairCheck (model51.B 6 ++ [step51.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair51_7 :
    pairCheck (model51.B 7 ++ [step51.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair51_8 :
    pairCheck (model51.B 8 ++ [step51.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair51_9 :
    pairCheck (model51.B 9 ++ [step51.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints51 (owner : Fin 10) :
    (model51.insert step51).B owner = model52.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair52_0 :
    pairCheck (model52.B 0 ++ [step52.q]) 9000000000000 0 12 0 1 100 12 = true := by
  rfl

theorem checkedPair52_3 :
    pairCheck (model52.B 3 ++ [step52.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair52_4 :
    pairCheck (model52.B 4 ++ [step52.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair52_5 :
    pairCheck (model52.B 5 ++ [step52.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair52_6 :
    pairCheck (model52.B 6 ++ [step52.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair52_8 :
    pairCheck (model52.B 8 ++ [step52.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair52_9 :
    pairCheck (model52.B 9 ++ [step52.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints52 (owner : Fin 10) :
    (model52.insert step52).B owner = model53.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair53_2 :
    pairCheck (model53.B 2 ++ [step53.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair53_3 :
    pairCheck (model53.B 3 ++ [step53.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair53_4 :
    pairCheck (model53.B 4 ++ [step53.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair53_5 :
    pairCheck (model53.B 5 ++ [step53.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair53_7 :
    pairCheck (model53.B 7 ++ [step53.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair53_8 :
    pairCheck (model53.B 8 ++ [step53.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair53_9 :
    pairCheck (model53.B 9 ++ [step53.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints53 (owner : Fin 10) :
    (model53.insert step53).B owner = model54.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair54_0 :
    pairCheck (model54.B 0 ++ [step54.q]) 9000000000000 0 12 0 1 100 12 = true := by
  rfl

theorem checkedPair54_2 :
    pairCheck (model54.B 2 ++ [step54.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair54_3 :
    pairCheck (model54.B 3 ++ [step54.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair54_4 :
    pairCheck (model54.B 4 ++ [step54.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair54_5 :
    pairCheck (model54.B 5 ++ [step54.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair54_6 :
    pairCheck (model54.B 6 ++ [step54.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair54_8 :
    pairCheck (model54.B 8 ++ [step54.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair54_9 :
    pairCheck (model54.B 9 ++ [step54.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints54 (owner : Fin 10) :
    (model54.insert step54).B owner = model55.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair55_0 :
    pairCheck (model55.B 0 ++ [step55.q]) 9000000000000 0 12 0 1 100 12 = true := by
  rfl

theorem checkedPair55_1 :
    pairCheck (model55.B 1 ++ [step55.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair55_2 :
    pairCheck (model55.B 2 ++ [step55.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair55_3 :
    pairCheck (model55.B 3 ++ [step55.q]) 9000000000000 3 6 0 1 100 12 = true := by
  rfl

theorem checkedPair55_5 :
    pairCheck (model55.B 5 ++ [step55.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair55_6 :
    pairCheck (model55.B 6 ++ [step55.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair55_7 :
    pairCheck (model55.B 7 ++ [step55.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair55_9 :
    pairCheck (model55.B 9 ++ [step55.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints55 (owner : Fin 10) :
    (model55.insert step55).B owner = model56.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness48Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([6750000000000, 9000000000000], [630000000000,
      -9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([3750000000000], [1020000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([5130000000000], [2250000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([2160000000000, 9000000000000], [2130000000000, -9000000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([1500000000000], [3090000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([1620000000000, 9000000000000], [5310000000000, 0]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([540000000000], [3750000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([0], [5310000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-630000000000,
      9000000000000], [7380000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3)) (.next
      ([-1020000000000], [4770000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.next
      ([-2250000000000], [7380000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-2130000000000,
      9000000000000], [4290000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-3090000000000], [4590000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-5310000000000,
      0], [6930000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-3750000000000], [4290000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.terminal (some (4, 2,
      3)) (some (4, 2, 0)) (some (4, 2, 3)))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness49Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6915000000000], [30000000000]) (some (8, 12, 5))
      (some (9, 12, 5)) (.next ([6915000000000], [195000000000]) (some (9, 12, 5)) (some (9, 12, 5))
      (.next ([6840000000000], [375000000000]) (some (9, 12, 5)) (some (9, 12, 5))
      fan49Owner0Part4))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness49Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4950000000000], [630000000000]) (some (4, 0, 6))
      (some (5, 0, 6)) (.next ([5190000000000, 9000000000000], [1380000000000, -9000000000000])
      (some (5, 0, 6)) (some (5, 0, 6)) (.next ([1995000000000], [1080000000000]) (some (5, 0, 6))
      (some (5, 0, 6)) (.next ([2430000000000], [1320000000000]) (some (5, 0, 6)) (some (5, 0, 6))
      (.next ([1950000000000], [1245000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next
      ([2250000000000], [1620000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([3870000000000],
      [2880000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([3570000000000], [3000000000000])
      (some (5, 0, 3)) (some (5, 0, 3)) (.next ([3870000000000], [3705000000000]) (some (5, 0, 3))
      (some (5, 0, 3)) (.next ([1875000000000], [1800000000000]) (some (5, 0, 3)) (some (5, 0, 3))
      (.next ([3045000000000], [3705000000000]) (some (5, 0, 3)) (some (5, 0, 3)) (.next
      ([3870000000000, 9000000000000], [5130000000000, -9000000000000]) (some (5, 0, 3)) (some (5,
      6, 3)) (.next ([1995000000000, 9000000000000], [3330000000000, -9000000000000]) (some (5, 6,
      3)) (some (5, 6, 3)) (.next ([2250000000000], [6750000000000]) (some (5, 6, 3)) (some (5, 6,
      3)) (.next ([1620000000000, 9000000000000], [5955000000000]) (some (5, 6, 3)) (some (5, 6, 3))
      fan49Owner3Part0))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness49Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6750000000000, 0], [630000000000,
      -9000000000000]) (some (5, 0, 2)) (some (5, 1, 2)) (.next ([6000000000000], [630000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([4875000000000], [885000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([6750000000000], [2250000000000]) (some (5, 1, 2)) (some (5, 1, 2))
      (.next ([885000000000], [450000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([750000000000], [1620000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2370000000000],
      [5460000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1485000000000], [5010000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1620000000000, 9000000000000], [6210000000000, 0])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([990000000000], [7125000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([0, 9000000000000], [750000000000, -9000000000000]) (some (5, 1, 2))
      (some (5, 1, 5)) (.next ([0, 0], [1620000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 1,
      5)) (.next ([-630000000000, 9000000000000], [7380000000000, -9000000000000]) (some (5, 1, 5))
      (some (5, 2, 5)) (.next ([-630000000000], [6630000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-885000000000], [5760000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-2250000000000], [9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-450000000000],
      [1335000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1620000000000], [2370000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5460000000000], [7830000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([-5010000000000], [6495000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-6210000000000, 0], [7830000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-7125000000000], [8115000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-750000000000, 9000000000000], [750000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5))
      (.terminal (some (0, 2, 5)) (some (0, 2, 5)) (some (0, 2, 5)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness50Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([4950000000000], [630000000000]) (some (4, 0, 6))
      (some (5, 0, 6)) (.next ([5190000000000, 9000000000000], [1380000000000, -9000000000000])
      (some (5, 0, 6)) (some (5, 0, 6)) (.next ([1995000000000], [1080000000000]) (some (5, 0, 6))
      (some (5, 0, 6)) (.next ([1950000000000], [1245000000000]) (some (5, 0, 6)) (some (5, 0, 6))
      (.next ([2250000000000], [1620000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next
      ([3570000000000], [3000000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([2805000000000],
      [2385000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([3870000000000], [3705000000000])
      (some (5, 0, 6)) (some (5, 0, 6)) (.next ([3420000000000], [4770000000000]) (some (5, 0, 6))
      (some (5, 0, 6)) (.next ([2805000000000], [4320000000000]) (some (5, 0, 6)) (some (5, 6, 6))
      (.next ([1995000000000, 9000000000000], [3330000000000, -9000000000000]) (some (5, 6, 3))
      (some (5, 6, 3)) (.next ([2805000000000, 9000000000000], [6570000000000, -9000000000000])
      (some (5, 6, 3)) (some (5, 6, 3)) (.next ([1620000000000, 9000000000000], [5955000000000])
      (some (5, 6, 3)) (some (5, 6, 3)) (.next ([615000000000], [2385000000000]) (some (5, 6, 3))
      (some (5, 6, 3)) (.next ([810000000000], [3240000000000]) (some (5, 6, 3)) (some (5, 6, 3))
      fan50Owner3Part0))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness50Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000], [1920000000000]) (some (4, 0,
      5)) (some (4, 1, 5)) fan50Owner4Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness51Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6915000000000], [30000000000]) (some (12, 2, 5))
      (some (12, 3, 5)) (.next ([6915000000000], [195000000000]) (some (12, 3, 5)) (some (12, 3, 5))
      (.next ([6840000000000], [375000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next
      ([6735000000000], [570000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next ([6645000000000],
      [750000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next ([2940000000000], [375000000000])
      (some (12, 3, 5)) (some (12, 3, 5)) (.next ([1290000000000], [165000000000]) (some (12, 3, 5))
      (some (12, 3, 5)) (.next ([810000000000], [105000000000]) (some (12, 3, 5)) (some (12, 3, 5))
      (.next ([6480000000000], [915000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next
      ([6540000000000], [945000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next ([645000000000],
      [105000000000]) (some (12, 3, 5)) (some (12, 3, 5)) fan51Owner0Part4))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness51Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([2370000000000, -9000000000000], [870000000000,
      9000000000000]) (some (5, 5, 2)) (some (5, 5, 3)) (.next ([2196000000000, -9000000000000],
      [1044000000000, 9000000000000]) (some (5, 5, 3)) (some (5, 5, 3)) (.next ([3474000000000],
      [2085000000000]) (some (5, 5, 3)) none (.next ([3300000000000], [2085000000000]) none none
      (.next ([2196000000000, 9000000000000], [1620000000000, -9000000000000]) (some (5, 1, 3))
      (some (5, 1, 3)) (.next ([1620000000000, 9000000000000], [1620000000000, 9000000000000]) (some
      (5, 1, 3)) (some (5, 2, 3)) (.next ([4050000000000], [5325000000000]) (some (5, 2, 3)) (some
      (5, 2, 3)) (.next ([2430000000000, -9000000000000], [5325000000000, 0]) (some (5, 2, 3)) (some
      (5, 2, 3)) (.next ([750000000000], [3240000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
      ([576000000000], [3240000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next ([0],
      [174000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next ([-870000000000, -9000000000000],
      [3240000000000, 0]) (some (5, 2, 3)) (some (5, 2, 4)) (.next ([-1044000000000,
      -9000000000000], [3240000000000, 0]) (some (5, 2, 4)) (some (5, 2, 4)) (.next
      ([-2085000000000], [5559000000000]) (some (5, 2, 4)) (some (5, 2, 4)) (.next
      ([-2085000000000], [5385000000000]) (some (5, 2, 4)) (some (5, 2, 4)) (.next ([-1620000000000,
      9000000000000], [3816000000000]) (some (5, 2, 4)) (some (5, 2, 4)) (.next ([-1620000000000,
      -9000000000000], [3240000000000, 18000000000000]) (some (5, 2, 4)) (some (5, 2, 4)) (.next
      ([-5325000000000], [9375000000000]) (some (5, 2, 4)) (some (5, 2, 4)) (.next ([-5325000000000,
      0], [7755000000000, -9000000000000]) (some (5, 2, 4)) (some (5, 2, 4)) (.next
      ([-3240000000000], [3990000000000]) (some (5, 2, 4)) (some (5, 2, 5)) (.next
      ([-3240000000000], [3816000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.terminal (some (5, 2,
      5)) (some (5, 2, 5)) (some (5, 2, 5)))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness52Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([6156000000000], [1260000000000]) (some (5, 0,
      2)) (some (5, 1, 3)) fan52Owner1Part0))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness52Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([2130000000000, -9000000000000], [786000000000,
      9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([4125000000000], [4116000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([1995000000000, 9000000000000], [3330000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([1620000000000, 9000000000000],
      [5310000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([834000000000], [2916000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([834000000000], [8226000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([375000000000], [4950000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([15000000000], [4935000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([0],
      [5310000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-786000000000, -9000000000000],
      [2916000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-4116000000000],
      [8241000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3330000000000, 9000000000000],
      [5325000000000, 0]) (some (0, 1, 4)) (some (0, 4, 4)) (.next ([-5310000000000, 0],
      [6930000000000, 9000000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-2916000000000],
      [3750000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-8226000000000], [9060000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-4950000000000], [5325000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-4935000000000], [4950000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.terminal (some (0, 4, 3)) (some (1, 4, 0)) (some (1, 4, 3)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness53Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6915000000000], [30000000000]) (some (8, 2, 5))
      (some (9, 3, 5)) (.next ([5100000000000], [75000000000]) (some (9, 3, 5)) (some (9, 3, 5))
      (.next ([4365000000000], [75000000000]) (some (9, 3, 5)) (some (9, 3, 5)) (.next
      ([6915000000000], [195000000000]) (some (9, 3, 5)) (some (9, 3, 5)) (.next ([5280000000000],
      [270000000000]) (some (9, 3, 5)) (some (9, 3, 5)) (.next ([6840000000000], [375000000000])
      (some (9, 3, 5)) (some (9, 3, 5)) (.next ([3990000000000], [270000000000]) (some (9, 3, 5))
      (some (9, 3, 5)) (.next ([5280000000000], [435000000000]) (some (9, 3, 5)) (some (9, 3, 5))
      (.next ([6735000000000], [570000000000]) (some (9, 3, 5)) (some (9, 3, 5)) (.next
      ([6645000000000], [750000000000]) (some (9, 3, 5)) (some (9, 3, 5)) (.next ([1290000000000],
      [165000000000]) (some (9, 3, 5)) (some (9, 3, 5)) (.next ([810000000000], [105000000000])
      (some (9, 3, 5)) (some (9, 3, 5)) (.next ([6480000000000], [915000000000]) (some (9, 3, 5))
      (some (9, 3, 5)) fan53Owner0Part4))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness53Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([6795000000000, 9000000000000], [3015000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([2430000000000, 9000000000000],
      [2205000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1620000000000,
      9000000000000], [7380000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0,
      0], [1620000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-3015000000000,
      9000000000000], [9810000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2205000000000,
      9000000000000], [4635000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-7380000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (0, 1, 3)) (some (0, 1, 3)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness54Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3015000000000, -9000000000000], [810000000000,
      9000000000000]) (some (4, 0, 1)) (some (4, 0, 4)) (.next ([2430000000000, 9000000000000],
      [2205000000000, -9000000000000]) (some (4, 0, 4)) (some (4, 0, 4)) (.next ([1620000000000,
      9000000000000], [1620000000000, 9000000000000]) (some (4, 0, 4)) (some (4, 1, 4)) (.next
      ([4635000000000], [5400000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([1620000000000,
      9000000000000], [4590000000000, -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([810000000000], [3825000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([0],
      [1620000000000, 9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-810000000000,
      -9000000000000], [3825000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-2205000000000, 9000000000000], [4635000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-1620000000000, -9000000000000], [3240000000000, 18000000000000]) (some (0, 1, 4)) (some (0,
      1, 4)) (.next ([-5400000000000], [10035000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-4590000000000, 9000000000000], [6210000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-3825000000000], [4635000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1,
      4)) (some (0, 1, 4)) (some (0, 1, 4)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness55Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([4875000000000], [1920000000000]) (some (5, 0,
      2)) (some (5, 1, 2)) (.next ([3255000000000], [1620000000000]) (some (5, 1, 2)) (some (5, 1,
      2)) (.next ([1620000000000], [1875000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([1245000000000, -9000000000000], [1620000000000, 9000000000000]) (some (5, 1, 2)) (some (5,
      1, 2)) (.next ([2865000000000], [6750000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([1620000000000, 9000000000000], [5130000000000, -9000000000000]) (some (5, 1, 2)) (some (5,
      1, 2)) (.next ([1620000000000, 9000000000000], [5175000000000]) (some (5, 1, 2)) (some (5, 1,
      2)) (.next ([1575000000000], [5175000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([1245000000000], [4875000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([0,
      9000000000000], [3255000000000, -9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([0], [5175000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([-1920000000000],
      [6795000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([-1620000000000], [4875000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([-1875000000000], [3495000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([-1620000000000, -9000000000000], [2865000000000]) (some (5, 1, 2))
      (some (5, 1, 3)) (.next ([-6750000000000], [9615000000000]) (some (5, 1, 3)) (some (5, 1, 3))
      (.next ([-5130000000000, 9000000000000], [6750000000000]) (some (5, 1, 3)) (some (5, 1, 3))
      (.next ([-5175000000000], [6795000000000, 9000000000000]) (some (5, 1, 3)) (some (5, 1, 3))
      (.next ([-5175000000000], [6750000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next
      ([-4875000000000], [6120000000000]) (some (5, 1, 3)) (some (5, 2, 3)) (.next ([-3255000000000,
      9000000000000], [3255000000000]) (some (5, 2, 3)) (some (5, 2, 5)) (.terminal (some (5, 2, 5))
      (some (0, 2, 5)) (some (5, 2, 5)))))))))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Sext180000190000
