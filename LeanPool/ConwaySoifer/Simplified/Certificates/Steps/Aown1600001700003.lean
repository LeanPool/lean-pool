/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs
import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700003Tails

/-!
# Aown 160000 170000 3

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown160000170000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown160000170000

theorem excluded24_0 : ExcludedOn (model24.B 0 ++ [step24.q]) 9000000000000 (model24.caps 0)
    (model24.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_1 : ExcludedOn (model24.B 1 ++ [step24.q]) 9000000000000 (model24.caps 1)
    (model24.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_2 : ExcludedOn (model24.B 2 ++ [step24.q]) 9000000000000 (model24.caps 2)
    (model24.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_3 : ExcludedOn (model24.B 3 ++ [step24.q]) 9000000000000 (model24.caps 3)
    (model24.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_5 : ExcludedOn (model24.B 5 ++ [step24.q]) 9000000000000 (model24.caps 5)
    (model24.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_6 : ExcludedOn (model24.B 6 ++ [step24.q]) 9000000000000 (model24.caps 6)
    (model24.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_7 : ExcludedOn (model24.B 7 ++ [step24.q]) 9000000000000 (model24.caps 7)
    (model24.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_8 : ExcludedOn (model24.B 8 ++ [step24.q]) 9000000000000 (model24.caps 8)
    (model24.ord 8) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4740000000000, -9000000000000], [1440000000000,
      9000000000000]) (some (0, 0, 3)) (some (0, 1, 3)) (.next ([5175000000000], [4785000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([3735000000000, -9000000000000], [4785000000000, 0])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([1395000000000], [3780000000000]) (some (0, 1, 3))
      (some (0, 3, 3)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3,
      2)) (.next ([-1440000000000, -9000000000000], [6180000000000, 0]) (some (0, 3, 2)) (some (0,
      3, 2)) (.next ([-4785000000000], [9960000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-4785000000000, 0], [8520000000000, -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-3780000000000], [5175000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded24_9 : ExcludedOn (model24.B 9 ++ [step24.q]) 9000000000000 (model24.caps 9)
    (model24.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked24 : StepValid model24 9000000000000 step24 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded24_0
    · exact excluded24_1
    · exact excluded24_2
    · exact excluded24_3
    · exact (hj rfl).elim
    · exact excluded24_5
    · exact excluded24_6
    · exact excluded24_7
    · exact excluded24_8
    · exact excluded24_9
theorem next24 : model24.insert step24 = model25 := by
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

theorem excluded25_0 : ExcludedOn (model25.B 0 ++ [step25.q]) 9000000000000 (model25.caps 0)
    (model25.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_1 : ExcludedOn (model25.B 1 ++ [step25.q]) 9000000000000 (model25.caps 1)
    (model25.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_2 : ExcludedOn (model25.B 2 ++ [step25.q]) 9000000000000 (model25.caps 2)
    (model25.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_3 : ExcludedOn (model25.B 3 ++ [step25.q]) 9000000000000 (model25.caps 3)
    (model25.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_5 : ExcludedOn (model25.B 5 ++ [step25.q]) 9000000000000 (model25.caps 5)
    (model25.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5730000000000, 0], [2310000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([1170000000000], [750000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([5730000000000], [3750000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) (some
      (4, 1, 2)) (some (4, 1, 3)) (.next ([4290000000000, -9000000000000], [5190000000000,
      9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([3810000000000], [4920000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.next ([690000000000, 9000000000000], [1920000000000, 0])
      (some (4, 1, 3)) (some (4, 1, 4)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (4, 1,
      4)) (some (4, 1, 4)) (.next ([-2310000000000, 9000000000000], [8040000000000, -9000000000000])
      (some (4, 1, 4)) (some (4, 2, 4)) (.next ([-750000000000], [1920000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-3750000000000], [9480000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-1440000000000, -9000000000000], [2880000000000, 18000000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-5190000000000, -9000000000000], [9480000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-4920000000000], [8730000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-1920000000000, 0], [2610000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded25_6 : ExcludedOn (model25.B 6 ++ [step25.q]) 9000000000000 (model25.caps 6)
    (model25.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_7 : ExcludedOn (model25.B 7 ++ [step25.q]) 9000000000000 (model25.caps 7)
    (model25.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_8 : ExcludedOn (model25.B 8 ++ [step25.q]) 9000000000000 (model25.caps 8)
    (model25.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_9 : ExcludedOn (model25.B 9 ++ [step25.q]) 9000000000000 (model25.caps 9)
    (model25.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked25 : StepValid model25 9000000000000 step25 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded25_0
    · exact excluded25_1
    · exact excluded25_2
    · exact excluded25_3
    · exact (hj rfl).elim
    · exact excluded25_5
    · exact excluded25_6
    · exact excluded25_7
    · exact excluded25_8
    · exact excluded25_9
theorem next25 : model25.insert step25 = model26 := by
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

theorem excluded26_0 : ExcludedOn (model26.B 0 ++ [step26.q]) 9000000000000 (model26.caps 0)
    (model26.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4320000000000], [60000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([2592000000000], [93000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([7050000000000], [360000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([8640000000000], [555000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([7560000000000],
      [555000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6788400000000, 2490000000000],
      [758400000000, 2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5970000000000],
      [780000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6390000000000], [1020000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6106800000000, 4980000000000], [1041600000000,
      -2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5991600000000, -2490000000000],
      [1156800000000, 4980000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5116800000000,
      4980000000000], [1101600000000, -2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([1838400000000, 2490000000000], [398400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5970000000000], [1440000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([3252000000000], [873000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6593400000000,
      2490000000000], [2008200000000, -4980000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6855000000000], [2145000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5708400000000,
      2490000000000], [1838400000000, 2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6991800000000, 4980000000000], [2406600000000, -2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([6195000000000], [2145000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5310000000000], [2100000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([4718400000000,
      2490000000000], [1898400000000, 2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6855000000000], [2805000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([4911600000000,
      -2490000000000], [2236800000000, 4980000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan26Owner0Part2))))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded26_1 : ExcludedOn (model26.B 1 ++ [step26.q]) 9000000000000 (model26.caps 1)
    (model26.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_2 : ExcludedOn (model26.B 2 ++ [step26.q]) 9000000000000 (model26.caps 2)
    (model26.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.split (0) (53) (142) (14200) (.witnessedFan (.next ([435000000000,
      -9000000000000], [0, 9000000000000]) (some (0, 5, 1)) (some (5, 5, 2)) (.next ([7605000000000,
      0], [960000000000, 9000000000000]) (some (5, 5, 2)) (some (5, 5, 2)) (.next ([7560000000000,
      0], [1005000000000, 9000000000000]) (some (5, 5, 2)) (some (5, 5, 2)) fan26Owner2Part0))))
      (.witnessedFan (.next ([7605000000000, 0], [960000000000, 9000000000000]) (some (0, 5, 1))
      (some (5, 5, 2)) fan26Owner2Part1))) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  decide +kernel

theorem excluded26_4 : ExcludedOn (model26.B 4 ++ [step26.q]) 9000000000000 (model26.caps 4)
    (model26.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_5 : ExcludedOn (model26.B 5 ++ [step26.q]) 9000000000000 (model26.caps 5)
    (model26.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_6 : ExcludedOn (model26.B 6 ++ [step26.q]) 9000000000000 (model26.caps 6)
    (model26.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_7 : ExcludedOn (model26.B 7 ++ [step26.q]) 9000000000000 (model26.caps 7)
    (model26.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_8 : ExcludedOn (model26.B 8 ++ [step26.q]) 9000000000000 (model26.caps 8)
    (model26.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_9 : ExcludedOn (model26.B 9 ++ [step26.q]) 9000000000000 (model26.caps 9)
    (model26.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked26 : StepValid model26 9000000000000 step26 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded26_0
    · exact excluded26_1
    · exact excluded26_2
    · exact (hj rfl).elim
    · exact excluded26_4
    · exact excluded26_5
    · exact excluded26_6
    · exact excluded26_7
    · exact excluded26_8
    · exact excluded26_9
theorem next26 : model26.insert step26 = model27 := by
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

theorem excluded27_0 : ExcludedOn (model27.B 0 ++ [step27.q]) 9000000000000 (model27.caps 0)
    (model27.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4320000000000], [60000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([2592000000000], [93000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([7050000000000], [360000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6788400000000, 2490000000000], [758400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5970000000000], [780000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6390000000000], [1020000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6106800000000,
      4980000000000], [1041600000000, -2490000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5991600000000, -2490000000000], [1156800000000, 4980000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5116800000000, 4980000000000], [1101600000000, -2490000000000]) (some (11, 2,
      5)) (some (11, 2, 5)) (.next ([1838400000000, 2490000000000], [398400000000, 2490000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5970000000000], [1440000000000]) (some (11, 2,
      5)) (some (11, 2, 5)) (.next ([3252000000000], [873000000000]) (some (11, 2, 5)) (some (11, 2,
      5)) (.next ([4980000000000], [1500000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5708400000000, 2490000000000], [1838400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([5310000000000], [2100000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([4718400000000, 2490000000000], [1898400000000, 2490000000000]) (some (11, 2, 5)) (some (11,
      2, 5)) (.next ([4911600000000, -2490000000000], [2236800000000, 4980000000000]) (some (11, 2,
      5)) (some (11, 2, 5)) (.next ([1530000000000], [720000000000]) (some (11, 2, 5)) (some (11, 2,
      5)) (.next ([3252000000000], [1533000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([4320000000000], [2160000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([3921600000000,
      -2490000000000], [2296800000000, 4980000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan27Owner0Part2))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded27_1 : ExcludedOn (model27.B 1 ++ [step27.q]) 9000000000000 (model27.caps 1)
    (model27.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_2 : ExcludedOn (model27.B 2 ++ [step27.q]) 9000000000000 (model27.caps 2)
    (model27.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8040000000000], [240000000000]) (some (0, 5, 1))
      (some (0, 5, 2)) (.next ([7605000000000, 0], [960000000000, 9000000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([7560000000000, 0], [1005000000000, 9000000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([7560000000000, -9000000000000], [1440000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([5790000000000, 0], [1440000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) fan27Owner2Part0)))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded27_4 : ExcludedOn (model27.B 4 ++ [step27.q]) 9000000000000 (model27.caps 4)
    (model27.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5250000000000], [480000000000]) (some (3, 0, 5))
      (some (3, 1, 5)) (.next ([4785000000000, 0], [480000000000, 9000000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) (.next ([6750000000000], [1530000000000, -9000000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) fan27Owner4Part0)))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded27_5 : ExcludedOn (model27.B 5 ++ [step27.q]) 9000000000000 (model27.caps 5)
    (model27.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_6 : ExcludedOn (model27.B 6 ++ [step27.q]) 9000000000000 (model27.caps 6)
    (model27.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_7 : ExcludedOn (model27.B 7 ++ [step27.q]) 9000000000000 (model27.caps 7)
    (model27.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_8 : ExcludedOn (model27.B 8 ++ [step27.q]) 9000000000000 (model27.caps 8)
    (model27.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_9 : ExcludedOn (model27.B 9 ++ [step27.q]) 9000000000000 (model27.caps 9)
    (model27.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked27 : StepValid model27 9000000000000 step27 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded27_0
    · exact excluded27_1
    · exact excluded27_2
    · exact (hj rfl).elim
    · exact excluded27_4
    · exact excluded27_5
    · exact excluded27_6
    · exact excluded27_7
    · exact excluded27_8
    · exact excluded27_9
theorem next27 : model27.insert step27 = model28 := by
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

theorem excluded28_0 : ExcludedOn (model28.B 0 ++ [step28.q]) 9000000000000 (model28.caps 0)
    (model28.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_1 : ExcludedOn (model28.B 1 ++ [step28.q]) 9000000000000 (model28.caps 1)
    (model28.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_2 : ExcludedOn (model28.B 2 ++ [step28.q]) 9000000000000 (model28.caps 2)
    (model28.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_3 : ExcludedOn (model28.B 3 ++ [step28.q]) 9000000000000 (model28.caps 3)
    (model28.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_4 : ExcludedOn (model28.B 4 ++ [step28.q]) 9000000000000 (model28.caps 4)
    (model28.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_6 : ExcludedOn (model28.B 6 ++ [step28.q]) 9000000000000 (model28.caps 6)
    (model28.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_7 : ExcludedOn (model28.B 7 ++ [step28.q]) 9000000000000 (model28.caps 7)
    (model28.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_8 : ExcludedOn (model28.B 8 ++ [step28.q]) 9000000000000 (model28.caps 8)
    (model28.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_9 : ExcludedOn (model28.B 9 ++ [step28.q]) 9000000000000 (model28.caps 9)
    (model28.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked28 : StepValid model28 9000000000000 step28 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded28_0
    · exact excluded28_1
    · exact excluded28_2
    · exact excluded28_3
    · exact excluded28_4
    · exact (hj rfl).elim
    · exact excluded28_6
    · exact excluded28_7
    · exact excluded28_8
    · exact excluded28_9
theorem next28 : model28.insert step28 = model29 := by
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

theorem excluded29_1 : ExcludedOn (model29.B 1 ++ [step29.q]) 9000000000000 (model29.caps 1)
    (model29.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7065000000000, 9000000000000], [1440000000000,
      -9000000000000]) none none (.next ([4185000000000, -9000000000000], [2880000000000, 0]) none
      none (.next ([1440000000000, 9000000000000], [1440000000000, 9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1440000000000, 9000000000000], [3240000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([945000000000], [7560000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([0], [6120000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([-1440000000000, 9000000000000], [8505000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([-2880000000000, 0], [7065000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-1440000000000, -9000000000000], [2880000000000, 18000000000000]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-3240000000000, 9000000000000], [4680000000000, 0]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-7560000000000], [8505000000000]) (some (3, 1, 2)) none
      (.terminal none none none))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel)
      0 1 100 (by decide +kernel)
  certify_fan

theorem excluded29_2 : ExcludedOn (model29.B 2 ++ [step29.q]) 9000000000000 (model29.caps 2)
    (model29.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([435000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) (.next ([435000000000, -9000000000000],
      [45000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4230000000000],
      [2400000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4185000000000], [2445000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([4185000000000, -9000000000000], [2880000000000, 0])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([2415000000000], [2880000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([1440000000000, -9000000000000], [1935000000000, 9000000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([480000000000], [1335000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([435000000000], [1335000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([480000000000], [7125000000000]) (some (0, 1, 2)) (some (0, 1, 3)) (.next
      ([435000000000], [7125000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [1440000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, -9000000000000],
      [435000000000, 0]) (some (0, 1, 3)) (some (0, 1, 4)) (.next ([-45000000000, -9000000000000],
      [480000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2400000000000],
      [6630000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2445000000000], [6630000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2880000000000, 0], [7065000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-2880000000000], [5295000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1935000000000, -9000000000000], [3375000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1335000000000], [1815000000000]) (some (0, 1, 4))
      (some (5, 1, 4)) (.next ([-1335000000000], [1770000000000]) (some (5, 1, 4)) (some (5, 1, 4))
      (.next ([-7125000000000], [7605000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
      ([-7125000000000], [7560000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.terminal (some (5, 1,
      4)) (some (5, 1, 0)) (some (5, 1, 4))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded29_3 : ExcludedOn (model29.B 3 ++ [step29.q]) 9000000000000 (model29.caps 3)
    (model29.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5475000000000], [555000000000]) (some (2, 0, 4))
      (some (3, 0, 4)) (.next ([6030000000000], [720000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([6195000000000], [1440000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([4590000000000, -9000000000000], [2160000000000, 9000000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([2745000000000], [2655000000000]) (some (3, 0, 4)) (some (3, 1, 4))
      (.next ([3375000000000], [6120000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([1935000000000, -9000000000000], [7560000000000, 9000000000000]) (some (3, 1, 4)) (some (3,
      1, 4)) (.next ([75000000000], [3300000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [1440000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-555000000000],
      [6030000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-720000000000], [6750000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1440000000000, -9000000000000], [7635000000000,
      9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2160000000000, -9000000000000],
      [6750000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2655000000000], [5400000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6120000000000], [9495000000000]) (some (0, 1, 2))
      (some (0, 4, 2)) (.next ([-7560000000000, -9000000000000], [9495000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-3300000000000], [3375000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded29_4 : ExcludedOn (model29.B 4 ++ [step29.q]) 9000000000000 (model29.caps 4)
    (model29.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_5 : ExcludedOn (model29.B 5 ++ [step29.q]) 9000000000000 (model29.caps 5)
    (model29.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_6 : ExcludedOn (model29.B 6 ++ [step29.q]) 9000000000000 (model29.caps 6)
    (model29.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_7 : ExcludedOn (model29.B 7 ++ [step29.q]) 9000000000000 (model29.caps 7)
    (model29.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_8 : ExcludedOn (model29.B 8 ++ [step29.q]) 9000000000000 (model29.caps 8)
    (model29.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_9 : ExcludedOn (model29.B 9 ++ [step29.q]) 9000000000000 (model29.caps 9)
    (model29.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked29 : StepValid model29 9000000000000 step29 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded29_1
    · exact excluded29_2
    · exact excluded29_3
    · exact excluded29_4
    · exact excluded29_5
    · exact excluded29_6
    · exact excluded29_7
    · exact excluded29_8
    · exact excluded29_9
theorem next29 : model29.insert step29 = model30 := by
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

theorem excluded30_0 : ExcludedOn (model30.B 0 ++ [step30.q]) 9000000000000 (model30.caps 0)
    (model30.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_1 : ExcludedOn (model30.B 1 ++ [step30.q]) 9000000000000 (model30.caps 1)
    (model30.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_2 : ExcludedOn (model30.B 2 ++ [step30.q]) 9000000000000 (model30.caps 2)
    (model30.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_3 : ExcludedOn (model30.B 3 ++ [step30.q]) 9000000000000 (model30.caps 3)
    (model30.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_4 : ExcludedOn (model30.B 4 ++ [step30.q]) 9000000000000 (model30.caps 4)
    (model30.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_6 : ExcludedOn (model30.B 6 ++ [step30.q]) 9000000000000 (model30.caps 6)
    (model30.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_7 : ExcludedOn (model30.B 7 ++ [step30.q]) 9000000000000 (model30.caps 7)
    (model30.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_8 : ExcludedOn (model30.B 8 ++ [step30.q]) 9000000000000 (model30.caps 8)
    (model30.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_9 : ExcludedOn (model30.B 9 ++ [step30.q]) 9000000000000 (model30.caps 9)
    (model30.ord 9) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6480000000000], [375000000000]) (some (4, 0, 1))
      (some (4, 1, 2)) (.next ([2625000000000], [615000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([1185000000000, -9000000000000], [615000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([825000000000, 9000000000000], [1800000000000, -9000000000000]) (some (4, 1, 2)) (some
      (4, 1, 3)) (.next ([2250000000000, 0], [6030000000000, -9000000000000]) (some (4, 1, 3)) (some
      (4, 1, 3)) (.next ([2250000000000], [7470000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([810000000000, -9000000000000], [7470000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([0, 0], [1440000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-375000000000], [6855000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-615000000000],
      [3240000000000]) (some (4, 1, 3)) (some (4, 1, 4)) (.next ([-615000000000], [1800000000000,
      -9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-1800000000000, 9000000000000],
      [2625000000000, 0]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-6030000000000, 9000000000000],
      [8280000000000, -9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-7470000000000],
      [9720000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-7470000000000], [8280000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1, 4)) (some (0, 1,
      4)) (some (0, 1, 4))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel)
      0 1 100 (by decide +kernel)
  certify_fan

theorem checked30 : StepValid model30 9000000000000 step30 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded30_0
    · exact excluded30_1
    · exact excluded30_2
    · exact excluded30_3
    · exact excluded30_4
    · exact (hj rfl).elim
    · exact excluded30_6
    · exact excluded30_7
    · exact excluded30_8
    · exact excluded30_9
theorem next30 : model30.insert step30 = model31 := by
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

theorem excluded31_1 : ExcludedOn (model31.B 1 ++ [step31.q]) 9000000000000 (model31.caps 1)
    (model31.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5565000000000, 9000000000000], [480000000000,
      -9000000000000]) none none (.next ([6045000000000], [555000000000]) none none (.next
      ([2685000000000, -9000000000000], [1920000000000, 0]) none none (.next ([1440000000000,
      9000000000000], [1440000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([1440000000000, 9000000000000], [3240000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([0], [6120000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-480000000000, 9000000000000], [6045000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-555000000000], [6600000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1920000000000,
      0], [4605000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-1440000000000, -9000000000000], [2880000000000, 18000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-3240000000000, 9000000000000], [4680000000000, 0]) (some (3, 1, 2)) (some (3,
      1, 2)) (.terminal (some (3, 1, 2)) none none))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded31_2 : ExcludedOn (model31.B 2 ++ [step31.q]) 9000000000000 (model31.caps 2)
    (model31.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([435000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) fan31Owner2Part0)) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded31_3 : ExcludedOn (model31.B 3 ++ [step31.q]) 9000000000000 (model31.caps 3)
    (model31.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_4 : ExcludedOn (model31.B 4 ++ [step31.q]) 9000000000000 (model31.caps 4)
    (model31.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_5 : ExcludedOn (model31.B 5 ++ [step31.q]) 9000000000000 (model31.caps 5)
    (model31.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_6 : ExcludedOn (model31.B 6 ++ [step31.q]) 9000000000000 (model31.caps 6)
    (model31.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_7 : ExcludedOn (model31.B 7 ++ [step31.q]) 9000000000000 (model31.caps 7)
    (model31.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_8 : ExcludedOn (model31.B 8 ++ [step31.q]) 9000000000000 (model31.caps 8)
    (model31.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_9 : ExcludedOn (model31.B 9 ++ [step31.q]) 9000000000000 (model31.caps 9)
    (model31.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked31 : StepValid model31 9000000000000 step31 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded31_1
    · exact excluded31_2
    · exact excluded31_3
    · exact excluded31_4
    · exact excluded31_5
    · exact excluded31_6
    · exact excluded31_7
    · exact excluded31_8
    · exact excluded31_9
theorem next31 : model31.insert step31 = model32 := by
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

end Aown160000170000
end ConwaySoifer.Simplified.Certificates
