/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs
import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext1800001900006
public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext180000190000

/-!
# Sext 180000 190000 6

Kernel-checked forced assignments and closed-interval exclusions.
-/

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

@[expose] public section

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext180000190000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext180000190000

theorem excluded48_0 : ExcludedOn (model48.B 0 ++ [step48.q]) 9000000000000 (model48.caps 0)
    (model48.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 12) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded48_1 : ExcludedOn (model48.B 1 ++ [step48.q]) 9000000000000 (model48.caps 1)
    (model48.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded48_2 : ExcludedOn (model48.B 2 ++ [step48.q]) 9000000000000 (model48.caps 2)
    (model48.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6750000000000, 9000000000000], [630000000000,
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
      3)) (some (4, 2, 0)) (some (4, 2, 3))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded48_4 : ExcludedOn (model48.B 4 ++ [step48.q]) 9000000000000 (model48.caps 4)
    (model48.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded48_5 : ExcludedOn (model48.B 5 ++ [step48.q]) 9000000000000 (model48.caps 5)
    (model48.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded48_6 : ExcludedOn (model48.B 6 ++ [step48.q]) 9000000000000 (model48.caps 6)
    (model48.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded48_7 : ExcludedOn (model48.B 7 ++ [step48.q]) 9000000000000 (model48.caps 7)
    (model48.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded48_8 : ExcludedOn (model48.B 8 ++ [step48.q]) 9000000000000 (model48.caps 8)
    (model48.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded48_9 : ExcludedOn (model48.B 9 ++ [step48.q]) 9000000000000 (model48.caps 9)
    (model48.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked48 : StepValid model48 9000000000000 step48 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded48_0
    · exact excluded48_1
    · exact excluded48_2
    · exact (hj rfl).elim
    · exact excluded48_4
    · exact excluded48_5
    · exact excluded48_6
    · exact excluded48_7
    · exact excluded48_8
    · exact excluded48_9
theorem next48 : model48.insert step48 = model49 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded49_0 : ExcludedOn (model49.B 0 ++ [step49.q]) 9000000000000 (model49.caps 0)
    (model49.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6915000000000], [30000000000]) (some (8, 12, 5))
      (some (9, 12, 5)) (.next ([6915000000000], [195000000000]) (some (9, 12, 5)) (some (9, 12, 5))
      (.next ([6840000000000], [375000000000]) (some (9, 12, 5)) (some (9, 12, 5))
      fan49Owner0Part4))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded49_1 : ExcludedOn (model49.B 1 ++ [step49.q]) 9000000000000 (model49.caps 1)
    (model49.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded49_2 : ExcludedOn (model49.B 2 ++ [step49.q]) 9000000000000 (model49.caps 2)
    (model49.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded49_3 : ExcludedOn (model49.B 3 ++ [step49.q]) 9000000000000 (model49.caps 3)
    (model49.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4950000000000], [630000000000]) (some (4, 0, 6))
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
      fan49Owner3Part0)))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded49_5 : ExcludedOn (model49.B 5 ++ [step49.q]) 9000000000000 (model49.caps 5)
    (model49.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6750000000000, 0], [630000000000,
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
      (.terminal (some (0, 2, 5)) (some (0, 2, 5)) (some (0, 2, 5))))))))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded49_6 : ExcludedOn (model49.B 6 ++ [step49.q]) 9000000000000 (model49.caps 6)
    (model49.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded49_7 : ExcludedOn (model49.B 7 ++ [step49.q]) 9000000000000 (model49.caps 7)
    (model49.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded49_8 : ExcludedOn (model49.B 8 ++ [step49.q]) 9000000000000 (model49.caps 8)
    (model49.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded49_9 : ExcludedOn (model49.B 9 ++ [step49.q]) 9000000000000 (model49.caps 9)
    (model49.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked49 : StepValid model49 9000000000000 step49 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded49_0
    · exact excluded49_1
    · exact excluded49_2
    · exact excluded49_3
    · exact (hj rfl).elim
    · exact excluded49_5
    · exact excluded49_6
    · exact excluded49_7
    · exact excluded49_8
    · exact excluded49_9
theorem next49 : model49.insert step49 = model50 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded50_1 : ExcludedOn (model50.B 1 ++ [step50.q]) 9000000000000 (model50.caps 1)
    (model50.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded50_2 : ExcludedOn (model50.B 2 ++ [step50.q]) 9000000000000 (model50.caps 2)
    (model50.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded50_3 : ExcludedOn (model50.B 3 ++ [step50.q]) 9000000000000 (model50.caps 3)
    (model50.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4950000000000], [630000000000]) (some (4, 0, 6))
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
      fan50Owner3Part0)))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded50_4 : ExcludedOn (model50.B 4 ++ [step50.q]) 9000000000000 (model50.caps 4)
    (model50.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4875000000000], [1920000000000]) (some (4, 0,
      5)) (some (4, 1, 5)) fan50Owner4Part0)) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded50_5 : ExcludedOn (model50.B 5 ++ [step50.q]) 9000000000000 (model50.caps 5)
    (model50.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.split (0) (101) (834) (83400) (.witnessedFan (.next ([7815000000000],
      [810000000000]) (some (5, 0, 2)) (some (5, 1, 2)) (.next ([4875000000000], [885000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([885000000000], [450000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) fan50Owner5Part0)))) (.witnessedFan (.next ([7815000000000], [810000000000])
      (some (5, 0, 2)) (some (5, 1, 2)) (.next ([4875000000000], [885000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([885000000000], [450000000000]) (some (5, 1, 2)) (some (5, 1, 2))
      (.next ([750000000000], [1620000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([2370000000000], [5460000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2055000000000],
      [5685000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1485000000000], [5010000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1620000000000, 9000000000000], [6210000000000, 0])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1605000000000], [7020000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([735000000000, 9000000000000], [5760000000000, 0]) (some (5, 1, 2))
      (some (5, 1, 5)) (.next ([810000000000], [6255000000000]) (some (5, 1, 5)) (some (5, 1, 5))
      (.next ([0, 0], [1620000000000, 9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next
      ([-810000000000], [8625000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next ([-885000000000],
      [5760000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-450000000000], [1335000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1620000000000], [2370000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([-5460000000000], [7830000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-5685000000000], [7740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-5010000000000], [6495000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-6210000000000,
      0], [7830000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-7020000000000], [8625000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5760000000000,
      0], [6495000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-6255000000000], [7065000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2,
      5)) (some (0, 2, 5)) (some (0, 2, 5)))))))))))))))))))))))))))) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  decide +kernel

theorem excluded50_6 : ExcludedOn (model50.B 6 ++ [step50.q]) 9000000000000 (model50.caps 6)
    (model50.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded50_7 : ExcludedOn (model50.B 7 ++ [step50.q]) 9000000000000 (model50.caps 7)
    (model50.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded50_8 : ExcludedOn (model50.B 8 ++ [step50.q]) 9000000000000 (model50.caps 8)
    (model50.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded50_9 : ExcludedOn (model50.B 9 ++ [step50.q]) 9000000000000 (model50.caps 9)
    (model50.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked50 : StepValid model50 9000000000000 step50 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded50_1
    · exact excluded50_2
    · exact excluded50_3
    · exact excluded50_4
    · exact excluded50_5
    · exact excluded50_6
    · exact excluded50_7
    · exact excluded50_8
    · exact excluded50_9
theorem next50 : model50.insert step50 = model51 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded51_0 : ExcludedOn (model51.B 0 ++ [step51.q]) 9000000000000 (model51.caps 0)
    (model51.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6915000000000], [30000000000]) (some (12, 2, 5))
      (some (12, 3, 5)) (.next ([6915000000000], [195000000000]) (some (12, 3, 5)) (some (12, 3, 5))
      (.next ([6840000000000], [375000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next
      ([6735000000000], [570000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next ([6645000000000],
      [750000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next ([2940000000000], [375000000000])
      (some (12, 3, 5)) (some (12, 3, 5)) (.next ([1290000000000], [165000000000]) (some (12, 3, 5))
      (some (12, 3, 5)) (.next ([810000000000], [105000000000]) (some (12, 3, 5)) (some (12, 3, 5))
      (.next ([6480000000000], [915000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next
      ([6540000000000], [945000000000]) (some (12, 3, 5)) (some (12, 3, 5)) (.next ([645000000000],
      [105000000000]) (some (12, 3, 5)) (some (12, 3, 5)) fan51Owner0Part4))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded51_1 : ExcludedOn (model51.B 1 ++ [step51.q]) 9000000000000 (model51.caps 1)
    (model51.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2370000000000, -9000000000000], [870000000000,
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
      5)) (some (5, 2, 5)) (some (5, 2, 5))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded51_3 : ExcludedOn (model51.B 3 ++ [step51.q]) 9000000000000 (model51.caps 3)
    (model51.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded51_4 : ExcludedOn (model51.B 4 ++ [step51.q]) 9000000000000 (model51.caps 4)
    (model51.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded51_5 : ExcludedOn (model51.B 5 ++ [step51.q]) 9000000000000 (model51.caps 5)
    (model51.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded51_6 : ExcludedOn (model51.B 6 ++ [step51.q]) 9000000000000 (model51.caps 6)
    (model51.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded51_7 : ExcludedOn (model51.B 7 ++ [step51.q]) 9000000000000 (model51.caps 7)
    (model51.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded51_8 : ExcludedOn (model51.B 8 ++ [step51.q]) 9000000000000 (model51.caps 8)
    (model51.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded51_9 : ExcludedOn (model51.B 9 ++ [step51.q]) 9000000000000 (model51.caps 9)
    (model51.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked51 : StepValid model51 9000000000000 step51 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded51_0
    · exact excluded51_1
    · exact (hj rfl).elim
    · exact excluded51_3
    · exact excluded51_4
    · exact excluded51_5
    · exact excluded51_6
    · exact excluded51_7
    · exact excluded51_8
    · exact excluded51_9
theorem next51 : model51.insert step51 = model52 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded52_0 : ExcludedOn (model52.B 0 ++ [step52.q]) 9000000000000 (model52.caps 0)
    (model52.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 12) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded52_1 : ExcludedOn (model52.B 1 ++ [step52.q]) 9000000000000 (model52.caps 1)
    (model52.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6156000000000], [1260000000000]) (some (5, 0,
      2)) (some (5, 1, 3)) fan52Owner1Part0)) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded52_2 : ExcludedOn (model52.B 2 ++ [step52.q]) 9000000000000 (model52.caps 2)
    (model52.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2130000000000, -9000000000000], [786000000000,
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
      (.terminal (some (0, 4, 3)) (some (1, 4, 0)) (some (1, 4, 3))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded52_3 : ExcludedOn (model52.B 3 ++ [step52.q]) 9000000000000 (model52.caps 3)
    (model52.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded52_4 : ExcludedOn (model52.B 4 ++ [step52.q]) 9000000000000 (model52.caps 4)
    (model52.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded52_5 : ExcludedOn (model52.B 5 ++ [step52.q]) 9000000000000 (model52.caps 5)
    (model52.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded52_6 : ExcludedOn (model52.B 6 ++ [step52.q]) 9000000000000 (model52.caps 6)
    (model52.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded52_8 : ExcludedOn (model52.B 8 ++ [step52.q]) 9000000000000 (model52.caps 8)
    (model52.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded52_9 : ExcludedOn (model52.B 9 ++ [step52.q]) 9000000000000 (model52.caps 9)
    (model52.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked52 : StepValid model52 9000000000000 step52 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded52_0
    · exact excluded52_1
    · exact excluded52_2
    · exact excluded52_3
    · exact excluded52_4
    · exact excluded52_5
    · exact excluded52_6
    · exact (hj rfl).elim
    · exact excluded52_8
    · exact excluded52_9
theorem next52 : model52.insert step52 = model53 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded53_0 : ExcludedOn (model53.B 0 ++ [step53.q]) 9000000000000 (model53.caps 0)
    (model53.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6915000000000], [30000000000]) (some (8, 2, 5))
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
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded53_2 : ExcludedOn (model53.B 2 ++ [step53.q]) 9000000000000 (model53.caps 2)
    (model53.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded53_3 : ExcludedOn (model53.B 3 ++ [step53.q]) 9000000000000 (model53.caps 3)
    (model53.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded53_4 : ExcludedOn (model53.B 4 ++ [step53.q]) 9000000000000 (model53.caps 4)
    (model53.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded53_5 : ExcludedOn (model53.B 5 ++ [step53.q]) 9000000000000 (model53.caps 5)
    (model53.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded53_6 : ExcludedOn (model53.B 6 ++ [step53.q]) 9000000000000 (model53.caps 6)
    (model53.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6795000000000, 9000000000000], [3015000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([2430000000000, 9000000000000],
      [2205000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1620000000000,
      9000000000000], [7380000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0,
      0], [1620000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-3015000000000,
      9000000000000], [9810000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2205000000000,
      9000000000000], [4635000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-7380000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (0, 1, 3)) (some (0, 1, 3))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded53_7 : ExcludedOn (model53.B 7 ++ [step53.q]) 9000000000000 (model53.caps 7)
    (model53.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded53_8 : ExcludedOn (model53.B 8 ++ [step53.q]) 9000000000000 (model53.caps 8)
    (model53.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded53_9 : ExcludedOn (model53.B 9 ++ [step53.q]) 9000000000000 (model53.caps 9)
    (model53.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked53 : StepValid model53 9000000000000 step53 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded53_0
    · exact (hj rfl).elim
    · exact excluded53_2
    · exact excluded53_3
    · exact excluded53_4
    · exact excluded53_5
    · exact excluded53_6
    · exact excluded53_7
    · exact excluded53_8
    · exact excluded53_9
theorem next53 : model53.insert step53 = model54 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded54_0 : ExcludedOn (model54.B 0 ++ [step54.q]) 9000000000000 (model54.caps 0)
    (model54.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 12) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded54_1 : ExcludedOn (model54.B 1 ++ [step54.q]) 9000000000000 (model54.caps 1)
    (model54.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3015000000000, -9000000000000], [810000000000,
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
      4)) (some (0, 1, 4)) (some (0, 1, 4))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded54_2 : ExcludedOn (model54.B 2 ++ [step54.q]) 9000000000000 (model54.caps 2)
    (model54.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded54_3 : ExcludedOn (model54.B 3 ++ [step54.q]) 9000000000000 (model54.caps 3)
    (model54.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded54_4 : ExcludedOn (model54.B 4 ++ [step54.q]) 9000000000000 (model54.caps 4)
    (model54.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded54_5 : ExcludedOn (model54.B 5 ++ [step54.q]) 9000000000000 (model54.caps 5)
    (model54.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded54_6 : ExcludedOn (model54.B 6 ++ [step54.q]) 9000000000000 (model54.caps 6)
    (model54.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded54_8 : ExcludedOn (model54.B 8 ++ [step54.q]) 9000000000000 (model54.caps 8)
    (model54.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded54_9 : ExcludedOn (model54.B 9 ++ [step54.q]) 9000000000000 (model54.caps 9)
    (model54.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked54 : StepValid model54 9000000000000 step54 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded54_0
    · exact excluded54_1
    · exact excluded54_2
    · exact excluded54_3
    · exact excluded54_4
    · exact excluded54_5
    · exact excluded54_6
    · exact (hj rfl).elim
    · exact excluded54_8
    · exact excluded54_9
theorem next54 : model54.insert step54 = model55 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded55_0 : ExcludedOn (model55.B 0 ++ [step55.q]) 9000000000000 (model55.caps 0)
    (model55.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 12) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded55_1 : ExcludedOn (model55.B 1 ++ [step55.q]) 9000000000000 (model55.caps 1)
    (model55.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded55_2 : ExcludedOn (model55.B 2 ++ [step55.q]) 9000000000000 (model55.caps 2)
    (model55.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded55_3 : ExcludedOn (model55.B 3 ++ [step55.q]) 9000000000000 (model55.caps 3)
    (model55.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded55_4 : ExcludedOn (model55.B 4 ++ [step55.q]) 9000000000000 (model55.caps 4)
    (model55.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4875000000000], [1920000000000]) (some (5, 0,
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
      (some (0, 2, 5)) (some (5, 2, 5))))))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded55_5 : ExcludedOn (model55.B 5 ++ [step55.q]) 9000000000000 (model55.caps 5)
    (model55.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded55_6 : ExcludedOn (model55.B 6 ++ [step55.q]) 9000000000000 (model55.caps 6)
    (model55.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded55_7 : ExcludedOn (model55.B 7 ++ [step55.q]) 9000000000000 (model55.caps 7)
    (model55.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded55_9 : ExcludedOn (model55.B 9 ++ [step55.q]) 9000000000000 (model55.caps 9)
    (model55.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked55 : StepValid model55 9000000000000 step55 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded55_0
    · exact excluded55_1
    · exact excluded55_2
    · exact excluded55_3
    · exact excluded55_4
    · exact excluded55_5
    · exact excluded55_6
    · exact excluded55_7
    · exact (hj rfl).elim
    · exact excluded55_9
theorem next55 : model55.insert step55 = model56 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

end Sext180000190000
end ConwaySoifer.Simplified.Certificates
