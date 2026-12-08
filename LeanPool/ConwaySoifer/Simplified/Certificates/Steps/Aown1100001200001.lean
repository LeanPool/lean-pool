/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs
import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown110000120000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1100001200001Tails

/-!
# Aown 110000 120000 1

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown110000120000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown110000120000

theorem excluded8_1 : ExcludedOn (model8.B 1 ++ [step8.q]) 9000000000000 (model8.caps 1) (model8.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4950000000000, 9000000000000], [300000000000,
      -9000000000000]) none none (.next ([5250000000000], [540000000000]) none none (.next
      ([2970000000000, -9000000000000], [1290000000000, 0]) none none (.next ([990000000000,
      9000000000000], [990000000000, 9000000000000]) none none (.next ([990000000000,
      9000000000000], [3510000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0], [5490000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-300000000000, 9000000000000], [5250000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-540000000000], [5790000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1290000000000,
      0], [4260000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-990000000000,
      -9000000000000], [1980000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3510000000000, 9000000000000], [4500000000000, 0]) (some (3, 1, 2)) none (.terminal none
      none none))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded8_2 : ExcludedOn (model8.B 2 ++ [step8.q]) 9000000000000 (model8.caps 2) (model8.ord
    2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8250000000000, 0], [495000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([3210000000000],
      [795000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2970000000000, -9000000000000],
      [1290000000000, 0]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([2025000000000, 0],
      [990000000000, 9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([1290000000000],
      [1725000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([1290000000000], [3750000000000])
      (some (0, 1, 1)) (some (0, 1, 1)) (.next ([495000000000], [5730000000000]) (some (0, 1, 1))
      (some (0, 1, 1)) (.next ([495000000000], [7755000000000]) (some (0, 1, 1)) (some (0, 1, 2))
      (.next ([300000000000, -9000000000000], [4740000000000, 9000000000000]) (some (0, 1, 2)) (some
      (0, 1, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-495000000000, -9000000000000], [8745000000000, 9000000000000]) (some (0, 1, 2))
      (some (0, 1, 3)) (.next ([-990000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-795000000000], [4005000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-1290000000000, 0], [4260000000000, -9000000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([-990000000000, -9000000000000], [3015000000000, 9000000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-1725000000000], [3015000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-3750000000000], [5040000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-5730000000000], [6225000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-7755000000000], [8250000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-4740000000000,
      -9000000000000], [5040000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_3 : ExcludedOn (model8.B 3 ++ [step8.q]) 9000000000000 (model8.caps 3) (model8.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_4 : ExcludedOn (model8.B 4 ++ [step8.q]) 9000000000000 (model8.caps 4) (model8.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_5 : ExcludedOn (model8.B 5 ++ [step8.q]) 9000000000000 (model8.caps 5) (model8.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_6 : ExcludedOn (model8.B 6 ++ [step8.q]) 9000000000000 (model8.caps 6) (model8.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_7 : ExcludedOn (model8.B 7 ++ [step8.q]) 9000000000000 (model8.caps 7) (model8.ord
    7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2970000000000, -9000000000000], [1290000000000,
      0]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([5250000000000], [4050000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([5250000000000], [5040000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([4260000000000, -9000000000000], [5040000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000, 9000000000000], [7020000000000,
      -18000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([990000000000, 9000000000000],
      [8010000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0],
      [8010000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-1290000000000,
      0], [4260000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-4050000000000, 9000000000000], [9300000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-5040000000000], [10290000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-5040000000000, 0], [9300000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2))
      (.next ([-7020000000000, 18000000000000], [8010000000000, -9000000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-8010000000000, 9000000000000], [9000000000000, 0]) (some (4, 0, 2))
      (some (4, 1, 2)) (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_8 : ExcludedOn (model8.B 8 ++ [step8.q]) 9000000000000 (model8.caps 8) (model8.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_9 : ExcludedOn (model8.B 9 ++ [step8.q]) 9000000000000 (model8.caps 9) (model8.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked8 : StepValid model8 9000000000000 step8 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded8_1
    · exact excluded8_2
    · exact excluded8_3
    · exact excluded8_4
    · exact excluded8_5
    · exact excluded8_6
    · exact excluded8_7
    · exact excluded8_8
    · exact excluded8_9
theorem next8 : model8.insert step8 = model9 := by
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

theorem excluded9_1 : ExcludedOn (model9.B 1 ++ [step9.q]) 9000000000000 (model9.caps 1) (model9.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3795000000000, 9000000000000], [330000000000,
      -9000000000000]) none none (.next ([4125000000000], [1695000000000]) none none (.next
      ([1815000000000, -9000000000000], [1320000000000, 0]) none none (.next ([990000000000,
      9000000000000], [990000000000, 9000000000000]) none none (.next ([990000000000,
      9000000000000], [3510000000000, -9000000000000]) none none (.next ([0], [5490000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-330000000000, 9000000000000],
      [4125000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1695000000000], [5820000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1320000000000, 0], [3135000000000,
      -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-990000000000, -9000000000000],
      [1980000000000, 18000000000000]) (some (3, 1, 2)) none (.next ([-3510000000000,
      9000000000000], [4500000000000, 0]) none none (.terminal none none none))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_2 : ExcludedOn (model9.B 2 ++ [step9.q]) 9000000000000 (model9.caps 2) (model9.ord
    2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8250000000000, 0], [495000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2055000000000],
      [825000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2025000000000, 0], [990000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([1815000000000, -9000000000000],
      [1320000000000, 0]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([255000000000, -9000000000000],
      [240000000000, 9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([1320000000000],
      [2850000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([1320000000000], [4875000000000])
      (some (0, 1, 1)) (some (0, 1, 1)) (.next ([495000000000], [5730000000000]) (some (0, 1, 1))
      (some (0, 1, 1)) (.next ([495000000000], [7755000000000]) (some (0, 1, 1)) (some (0, 1, 2))
      (.next ([330000000000, -9000000000000], [5865000000000, 9000000000000]) (some (0, 1, 2)) (some
      (0, 1, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-495000000000, -9000000000000], [8745000000000, 9000000000000]) (some (0, 1, 2))
      (some (0, 1, 3)) (.next ([-990000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-825000000000], [2880000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-990000000000, -9000000000000], [3015000000000, 9000000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-1320000000000, 0], [3135000000000, -9000000000000]) (some (0, 1,
      3)) (some (0, 1, 3)) (.next ([-240000000000, -9000000000000], [495000000000, 0]) (some (0, 1,
      3)) (some (0, 1, 3)) (.next ([-2850000000000], [4170000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([-4875000000000], [6195000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-5730000000000], [6225000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-7755000000000], [8250000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-5865000000000,
      -9000000000000], [6195000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_3 : ExcludedOn (model9.B 3 ++ [step9.q]) 9000000000000 (model9.caps 3) (model9.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_4 : ExcludedOn (model9.B 4 ++ [step9.q]) 9000000000000 (model9.caps 4) (model9.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_5 : ExcludedOn (model9.B 5 ++ [step9.q]) 9000000000000 (model9.caps 5) (model9.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_6 : ExcludedOn (model9.B 6 ++ [step9.q]) 9000000000000 (model9.caps 6) (model9.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_7 : ExcludedOn (model9.B 7 ++ [step9.q]) 9000000000000 (model9.caps 7) (model9.ord
    7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1815000000000, -9000000000000], [1320000000000,
      0]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([4125000000000], [5205000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([4125000000000], [6195000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([3135000000000, -9000000000000], [6195000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000, 9000000000000], [7020000000000,
      -18000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([990000000000, 9000000000000],
      [8010000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0],
      [8010000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-1320000000000,
      0], [3135000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-5205000000000, 9000000000000], [9330000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-6195000000000], [10320000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-6195000000000, 0], [9330000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2))
      (.next ([-7020000000000, 18000000000000], [8010000000000, -9000000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([-8010000000000, 9000000000000], [9000000000000, 0]) (some (4, 0, 2))
      (some (4, 1, 2)) (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2)))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_8 : ExcludedOn (model9.B 8 ++ [step9.q]) 9000000000000 (model9.caps 8) (model9.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_9 : ExcludedOn (model9.B 9 ++ [step9.q]) 9000000000000 (model9.caps 9) (model9.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked9 : StepValid model9 9000000000000 step9 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded9_1
    · exact excluded9_2
    · exact excluded9_3
    · exact excluded9_4
    · exact excluded9_5
    · exact excluded9_6
    · exact excluded9_7
    · exact excluded9_8
    · exact excluded9_9
theorem next9 : model9.insert step9 = model10 := by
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

theorem excluded10_1 : ExcludedOn (model10.B 1 ++ [step10.q]) 9000000000000 (model10.caps 1)
    (model10.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1365000000000, 9000000000000], [495000000000,
      -9000000000000]) none none (.next ([870000000000, -9000000000000], [615000000000,
      9000000000000]) none none (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) none none (.next ([1860000000000], [4125000000000]) none none (.next
      ([990000000000, 9000000000000], [3510000000000, -9000000000000]) none none (.next ([0],
      [5490000000000, 9000000000000]) none none (.next ([-495000000000, 9000000000000],
      [1860000000000]) none none (.next ([-615000000000, -9000000000000], [1485000000000, 0]) none
      none (.next ([-990000000000, -9000000000000], [1980000000000, 18000000000000]) none none
      (.next ([-4125000000000], [5985000000000]) none none (.next ([-3510000000000, 9000000000000],
      [4500000000000, 0]) none none (.terminal none none none))))))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_2 : ExcludedOn (model10.B 2 ++ [step10.q]) 9000000000000 (model10.caps 2)
    (model10.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8250000000000, 0], [495000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2025000000000, 0],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([615000000000],
      [375000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([870000000000, -9000000000000],
      [615000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([255000000000,
      -9000000000000], [240000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next
      ([1485000000000], [5115000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1485000000000],
      [7140000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([495000000000], [5730000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([495000000000], [7755000000000]) (some (0, 4, 1))
      (some (0, 4, 2)) (.next ([495000000000, -9000000000000], [8130000000000, 9000000000000]) (some
      (0, 4, 2)) (some (0, 4, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-495000000000, -9000000000000], [8745000000000, 9000000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-990000000000, -9000000000000], [9000000000000, 0])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-990000000000, -9000000000000], [3015000000000,
      9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-375000000000], [990000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-615000000000, -9000000000000], [1485000000000, 0])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-240000000000, -9000000000000], [495000000000, 0])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-5115000000000], [6600000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-7140000000000], [8625000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-5730000000000], [6225000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-7755000000000], [8250000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-8130000000000,
      -9000000000000], [8625000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_3 : ExcludedOn (model10.B 3 ++ [step10.q]) 9000000000000 (model10.caps 3)
    (model10.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_4 : ExcludedOn (model10.B 4 ++ [step10.q]) 9000000000000 (model10.caps 4)
    (model10.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_5 : ExcludedOn (model10.B 5 ++ [step10.q]) 9000000000000 (model10.caps 5)
    (model10.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_6 : ExcludedOn (model10.B 6 ++ [step10.q]) 9000000000000 (model10.caps 6)
    (model10.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8505000000000, 9000000000000], [870000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([7515000000000], [1860000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([6525000000000, -9000000000000], [1860000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 3)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (3, 0, 3)) (some (3, 0, 3)) (.next ([-870000000000, 9000000000000],
      [9375000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([-1860000000000], [9375000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1860000000000], [8385000000000, -9000000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-990000000000, -9000000000000], [1980000000000,
      18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1,
      3)) (some (0, 1, 3))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded10_7 : ExcludedOn (model10.B 7 ++ [step10.q]) 9000000000000 (model10.caps 7)
    (model10.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_8 : ExcludedOn (model10.B 8 ++ [step10.q]) 9000000000000 (model10.caps 8)
    (model10.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_9 : ExcludedOn (model10.B 9 ++ [step10.q]) 9000000000000 (model10.caps 9)
    (model10.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked10 : StepValid model10 9000000000000 step10 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded10_1
    · exact excluded10_2
    · exact excluded10_3
    · exact excluded10_4
    · exact excluded10_5
    · exact excluded10_6
    · exact excluded10_7
    · exact excluded10_8
    · exact excluded10_9
theorem next10 : model10.insert step10 = model11 := by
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

theorem excluded11_1 : ExcludedOn (model11.B 1 ++ [step11.q]) 9000000000000 (model11.caps 1)
    (model11.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1272000000000, 9000000000000], [510000000000,
      -9000000000000]) none none (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) none none (.next ([1782000000000], [4218000000000]) none none (.next
      ([990000000000, 9000000000000], [3510000000000, -9000000000000]) none none (.next ([0],
      [5490000000000, 9000000000000]) none none (.next ([-510000000000, 9000000000000],
      [1782000000000]) none none (.next ([-990000000000, -9000000000000], [1980000000000,
      18000000000000]) none none (.next ([-4218000000000], [6000000000000]) none none (.next
      ([-3510000000000, 9000000000000], [4500000000000, 0]) none none (.terminal none none
      none))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded11_2 : ExcludedOn (model11.B 2 ++ [step11.q]) 9000000000000 (model11.caps 2)
    (model11.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8250000000000, 0], [495000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2025000000000, 0],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([537000000000],
      [468000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([792000000000, -9000000000000],
      [708000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([255000000000,
      -9000000000000], [240000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next
      ([1500000000000], [5193000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([1500000000000],
      [7218000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([495000000000], [5730000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([495000000000], [7755000000000]) (some (0, 4, 1))
      (some (0, 4, 2)) (.next ([510000000000, -9000000000000], [8208000000000, 9000000000000]) (some
      (0, 4, 2)) (some (0, 4, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-495000000000, -9000000000000], [8745000000000, 9000000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-990000000000, -9000000000000], [9000000000000, 0])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-990000000000, -9000000000000], [3015000000000,
      9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-468000000000], [1005000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-708000000000, -9000000000000], [1500000000000, 0])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-240000000000, -9000000000000], [495000000000, 0])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-5193000000000], [6693000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-7218000000000], [8718000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-5730000000000], [6225000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-7755000000000], [8250000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-8208000000000,
      -9000000000000], [8718000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded11_3 : ExcludedOn (model11.B 3 ++ [step11.q]) 9000000000000 (model11.caps 3)
    (model11.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_4 : ExcludedOn (model11.B 4 ++ [step11.q]) 9000000000000 (model11.caps 4)
    (model11.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_5 : ExcludedOn (model11.B 5 ++ [step11.q]) 9000000000000 (model11.caps 5)
    (model11.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_6 : ExcludedOn (model11.B 6 ++ [step11.q]) 9000000000000 (model11.caps 6)
    (model11.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8490000000000, 9000000000000], [792000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([7500000000000], [1782000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([6510000000000, -9000000000000], [1782000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 3)) (.next ([0, 0], [990000000000,
      9000000000000]) (some (3, 0, 3)) (some (3, 0, 3)) (.next ([-792000000000, 9000000000000],
      [9282000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([-1782000000000], [9282000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1782000000000], [8292000000000, -9000000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-990000000000, -9000000000000], [1980000000000,
      18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1,
      3)) (some (0, 1, 3))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded11_7 : ExcludedOn (model11.B 7 ++ [step11.q]) 9000000000000 (model11.caps 7)
    (model11.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_8 : ExcludedOn (model11.B 8 ++ [step11.q]) 9000000000000 (model11.caps 8)
    (model11.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_9 : ExcludedOn (model11.B 9 ++ [step11.q]) 9000000000000 (model11.caps 9)
    (model11.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked11 : StepValid model11 9000000000000 step11 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded11_1
    · exact excluded11_2
    · exact excluded11_3
    · exact excluded11_4
    · exact excluded11_5
    · exact excluded11_6
    · exact excluded11_7
    · exact excluded11_8
    · exact excluded11_9
theorem next11 : model11.insert step11 = model12 := by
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

theorem excluded12_0 : ExcludedOn (model12.B 0 ++ [step12.q]) 9000000000000 (model12.caps 0)
    (model12.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_1 : ExcludedOn (model12.B 1 ++ [step12.q]) 9000000000000 (model12.caps 1)
    (model12.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_2 : ExcludedOn (model12.B 2 ++ [step12.q]) 9000000000000 (model12.caps 2)
    (model12.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_3 : ExcludedOn (model12.B 3 ++ [step12.q]) 9000000000000 (model12.caps 3)
    (model12.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_4 : ExcludedOn (model12.B 4 ++ [step12.q]) 9000000000000 (model12.caps 4)
    (model12.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([990000000000, 0], [0, 9000000000000]) (some (4,
      0, 1)) (some (4, 1, 1)) (.next ([7080000000000], [1920000000000]) (some (4, 1, 1)) (some (4,
      1, 2)) (.next ([6090000000000, -9000000000000], [1920000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([7080000000000, 0], [2910000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([6090000000000], [2910000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([990000000000, 9000000000000], [990000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1,
      4)) (.next ([0, 9000000000000], [990000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([0,
      0], [990000000000, 9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([0,
      -9000000000000], [990000000000, 9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next
      ([-1920000000000], [9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next
      ([-1920000000000], [8010000000000, -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-2910000000000, -9000000000000], [9990000000000, 9000000000000]) (some (0, 1, 4)) (some (0,
      1, 4)) (.next ([-2910000000000], [9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-990000000000, -9000000000000], [1980000000000, 18000000000000]) (some (0, 1, 4)) (some (0,
      1, 4)) (.next ([-990000000000], [990000000000, 9000000000000]) (some (0, 1, 4)) (some (0, 1,
      4)) (.terminal (some (0, 1, 4)) (some (0, 1, 4)) (some (0, 1, 4))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded12_5 : ExcludedOn (model12.B 5 ++ [step12.q]) 9000000000000 (model12.caps 5)
    (model12.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_6 : ExcludedOn (model12.B 6 ++ [step12.q]) 9000000000000 (model12.caps 6)
    (model12.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_7 : ExcludedOn (model12.B 7 ++ [step12.q]) 9000000000000 (model12.caps 7)
    (model12.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_9 : ExcludedOn (model12.B 9 ++ [step12.q]) 9000000000000 (model12.caps 9)
    (model12.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked12 : StepValid model12 9000000000000 step12 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded12_0
    · exact excluded12_1
    · exact excluded12_2
    · exact excluded12_3
    · exact excluded12_4
    · exact excluded12_5
    · exact excluded12_6
    · exact excluded12_7
    · exact (hj rfl).elim
    · exact excluded12_9
theorem next12 : model12.insert step12 = model13 := by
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

theorem excluded13_0 : ExcludedOn (model13.B 0 ++ [step13.q]) 9000000000000 (model13.caps 0)
    (model13.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7720800000000, 5280000000000], [84600000000,
      -2640000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([6468000000000], [255000000000])
      (some (10, 1, 3)) (some (10, 1, 3)) (.next ([720000000000], [30000000000]) (some (10, 1, 3))
      (some (10, 1, 3)) (.next ([6375000000000], [270000000000]) (some (10, 1, 3)) (some (10, 1, 3))
      (.next ([6468000000000], [282000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next
      ([6375000000000], [297000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([7508400000000,
      2640000000000], [572400000000, 2640000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next
      ([7430400000000, 2640000000000], [665400000000, 2640000000000]) (some (10, 1, 3)) (some (10,
      1, 3)) (.next ([3945000000000], [435000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next
      ([3945000000000], [462000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([6927600000000,
      -2640000000000], [862800000000, 5280000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next
      ([6470400000000, 2640000000000], [919200000000, -5280000000000]) (some (10, 1, 3)) (some (10,
      1, 3)) (.next ([2790000000000], [465000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next
      ([6760800000000, 5280000000000], [1209600000000, -2640000000000]) (some (10, 1, 3)) (some (10,
      1, 3)) (.next ([7305000000000], [1335000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next
      ([2070000000000], [435000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([2070000000000],
      [462000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([6470400000000, 2640000000000],
      [1790400000000, 2640000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([4875000000000],
      [1500000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([3720000000000], [1530000000000])
      (some (10, 1, 3)) (some (10, 1, 3)) (.next ([5455800000000, 5280000000000], [2514600000000,
      -2640000000000]) (some (10, 1, 3)) (some (10, 1, 3)) (.next ([3000000000000], [1500000000000])
      (some (10, 1, 3)) (some (10, 1, 3)) (.next ([5165400000000, 2640000000000], [3095400000000,
      2640000000000]) (some (10, 1, 3)) (some (10, 1, 3)) fan13Owner0Part2))))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded13_1 : ExcludedOn (model13.B 1 ++ [step13.q]) 9000000000000 (model13.caps 1)
    (model13.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_2 : ExcludedOn (model13.B 2 ++ [step13.q]) 9000000000000 (model13.caps 2)
    (model13.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8250000000000, 0], [495000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([6930000000000],
      [2325000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([6690000000000, -9000000000000],
      [2820000000000, 0]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([2025000000000, 0],
      [990000000000, 9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([1500000000000],
      [1320000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([255000000000, -9000000000000],
      [240000000000, 9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([510000000000,
      -9000000000000], [1320000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([705000000000],
      [2820000000000]) (some (0, 1, 1)) (some (4, 1, 1)) (.next ([495000000000], [5730000000000])
      (some (4, 1, 1)) (some (4, 1, 1)) (.next ([495000000000], [7755000000000]) (some (4, 1, 1))
      (some (4, 1, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([-495000000000, -9000000000000], [8745000000000, 9000000000000]) (some (4, 1, 2))
      (some (4, 1, 3)) (.next ([-990000000000, -9000000000000], [9000000000000, 0]) (some (4, 1, 3))
      (some (4, 1, 3)) (.next ([-2325000000000], [9255000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-2820000000000, 0], [9510000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1,
      3)) (.next ([-990000000000, -9000000000000], [3015000000000, 9000000000000]) (some (4, 1, 3))
      (some (4, 1, 3)) (.next ([-1320000000000], [2820000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-240000000000, -9000000000000], [495000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-1320000000000, 0], [1830000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1,
      3)) (.next ([-2820000000000], [3525000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-5730000000000], [6225000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-7755000000000], [8250000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded13_4 : ExcludedOn (model13.B 4 ++ [step13.q]) 9000000000000 (model13.caps 4)
    (model13.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_5 : ExcludedOn (model13.B 5 ++ [step13.q]) 9000000000000 (model13.caps 5)
    (model13.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_6 : ExcludedOn (model13.B 6 ++ [step13.q]) 9000000000000 (model13.caps 6)
    (model13.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_7 : ExcludedOn (model13.B 7 ++ [step13.q]) 9000000000000 (model13.caps 7)
    (model13.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_8 : ExcludedOn (model13.B 8 ++ [step13.q]) 9000000000000 (model13.caps 8)
    (model13.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_9 : ExcludedOn (model13.B 9 ++ [step13.q]) 9000000000000 (model13.caps 9)
    (model13.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked13 : StepValid model13 9000000000000 step13 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded13_0
    · exact excluded13_1
    · exact excluded13_2
    · exact (hj rfl).elim
    · exact excluded13_4
    · exact excluded13_5
    · exact excluded13_6
    · exact excluded13_7
    · exact excluded13_8
    · exact excluded13_9
theorem next13 : model13.insert step13 = model14 := by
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

theorem excluded14_0 : ExcludedOn (model14.B 0 ++ [step14.q]) 9000000000000 (model14.caps 0)
    (model14.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7720800000000, 5280000000000], [84600000000,
      -2640000000000]) (some (8, 10, 3)) (some (9, 10, 3)) (.next ([7968000000000], [192000000000])
      (some (9, 10, 3)) (some (9, 10, 3)) (.next ([7890000000000], [285000000000]) (some (9, 10, 3))
      (some (9, 10, 3)) (.next ([6468000000000], [255000000000]) (some (9, 10, 3)) (some (9, 10, 3))
      (.next ([720000000000], [30000000000]) (some (9, 10, 3)) (some (9, 10, 3)) (.next
      ([6375000000000], [270000000000]) (some (9, 10, 3)) (some (9, 10, 3)) (.next ([6468000000000],
      [282000000000]) (some (9, 10, 3)) (some (9, 10, 3)) (.next ([6375000000000], [297000000000])
      (some (9, 10, 3)) (some (9, 10, 3)) (.next ([7508400000000, 2640000000000], [572400000000,
      2640000000000]) (some (9, 10, 3)) (some (9, 10, 3)) (.next ([7430400000000, 2640000000000],
      [665400000000, 2640000000000]) (some (9, 10, 3)) (some (9, 10, 3)) (.next ([3945000000000],
      [435000000000]) (some (9, 10, 3)) (some (9, 10, 3)) (.next ([3945000000000], [462000000000])
      (some (9, 10, 3)) (some (9, 10, 3)) (.next ([6927600000000, -2640000000000], [862800000000,
      5280000000000]) (some (9, 10, 3)) (some (9, 10, 3)) (.next ([6849600000000, -2640000000000],
      [955800000000, 5280000000000]) (some (9, 10, 3)) (some (9, 1, 3)) (.next ([2790000000000],
      [465000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([2790000000000], [492000000000])
      (some (9, 1, 3)) (some (9, 1, 3)) (.next ([2070000000000], [435000000000]) (some (9, 1, 3))
      (some (9, 1, 3)) (.next ([2070000000000], [462000000000]) (some (9, 1, 3)) (some (9, 1, 3))
      (.next ([5455800000000, 5280000000000], [2514600000000, -2640000000000]) (some (9, 1, 3))
      (some (9, 1, 3)) (.next ([5625000000000], [2715000000000]) (some (9, 1, 3)) (some (9, 1, 3))
      (.next ([5165400000000, 2640000000000], [3095400000000, 2640000000000]) (some (9, 1, 3)) (some
      (9, 1, 3)) fan14Owner0Part2))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded14_1 : ExcludedOn (model14.B 1 ++ [step14.q]) 9000000000000 (model14.caps 1)
    (model14.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_2 : ExcludedOn (model14.B 2 ++ [step14.q]) 9000000000000 (model14.caps 2)
    (model14.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_3 : ExcludedOn (model14.B 3 ++ [step14.q]) 9000000000000 (model14.caps 3)
    (model14.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7920000000000, -9000000000000], [330000000000,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([6840000000000], [750000000000])
      (some (3, 0, 4)) (some (3, 4, 4)) (.next ([7800000000000], [1110000000000]) (some (3, 4, 1))
      (some (3, 4, 1)) (.next ([960000000000], [360000000000]) (some (3, 4, 1)) (some (3, 4, 1))
      (.next ([1320000000000], [6180000000000]) (some (3, 4, 1)) (some (3, 4, 2)) (.next
      ([660000000000], [8250000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([330000000000,
      -9000000000000], [7170000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([0], [990000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-330000000000,
      -9000000000000], [8250000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-750000000000],
      [7590000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1110000000000], [8910000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-360000000000], [1320000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-6180000000000], [7500000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([-8250000000000], [8910000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-7170000000000, -9000000000000], [7500000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded14_5 : ExcludedOn (model14.B 5 ++ [step14.q]) 9000000000000 (model14.caps 5)
    (model14.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8340000000000], [750000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) (.next ([7350000000000, -9000000000000], [1740000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([240000000000, 9000000000000],
      [8100000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-750000000000],
      [9090000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-1740000000000, -9000000000000],
      [9090000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-990000000000, -9000000000000],
      [1980000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-8100000000000,
      9000000000000], [8340000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded14_6 : ExcludedOn (model14.B 6 ++ [step14.q]) 9000000000000 (model14.caps 6)
    (model14.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_7 : ExcludedOn (model14.B 7 ++ [step14.q]) 9000000000000 (model14.caps 7)
    (model14.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_8 : ExcludedOn (model14.B 8 ++ [step14.q]) 9000000000000 (model14.caps 8)
    (model14.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_9 : ExcludedOn (model14.B 9 ++ [step14.q]) 9000000000000 (model14.caps 9)
    (model14.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked14 : StepValid model14 9000000000000 step14 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded14_0
    · exact excluded14_1
    · exact excluded14_2
    · exact excluded14_3
    · exact (hj rfl).elim
    · exact excluded14_5
    · exact excluded14_6
    · exact excluded14_7
    · exact excluded14_8
    · exact excluded14_9
theorem next14 : model14.insert step14 = model15 := by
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

theorem excluded15_0 : ExcludedOn (model15.B 0 ++ [step15.q]) 9000000000000 (model15.caps 0)
    (model15.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7720800000000, 5280000000000], [84600000000,
      -2640000000000]) (some (8, 1, 3)) (some (9, 1, 3)) (.next ([6468000000000], [255000000000])
      (some (9, 1, 3)) (some (9, 1, 3)) (.next ([720000000000], [30000000000]) (some (9, 1, 3))
      (some (9, 1, 3)) (.next ([6375000000000], [270000000000]) (some (9, 1, 3)) (some (9, 1, 3))
      (.next ([6468000000000], [282000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next
      ([6375000000000], [297000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([7508400000000,
      2640000000000], [572400000000, 2640000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next
      ([7430400000000, 2640000000000], [665400000000, 2640000000000]) (some (9, 1, 3)) (some (9, 1,
      3)) (.next ([3945000000000], [435000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next
      ([3945000000000], [462000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([6927600000000,
      -2640000000000], [862800000000, 5280000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next
      ([6849600000000, -2640000000000], [955800000000, 5280000000000]) (some (9, 1, 3)) (some (9, 1,
      3)) (.next ([2790000000000], [465000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next
      ([2790000000000], [492000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([2070000000000],
      [435000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([2070000000000], [462000000000])
      (some (9, 1, 3)) (some (9, 1, 3)) (.next ([5625000000000], [2145000000000]) (some (9, 1, 3))
      (some (9, 1, 3)) (.next ([5455800000000, 5280000000000], [2514600000000, -2640000000000])
      (some (9, 1, 3)) (some (9, 1, 3)) (.next ([5165400000000, 2640000000000], [3095400000000,
      2640000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([4500000000000], [3300000000000])
      (some (9, 1, 3)) (some (9, 1, 3)) (.next ([4584600000000, -2640000000000], [3385800000000,
      5280000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([4330800000000, 5280000000000],
      [3669600000000, -2640000000000]) (some (9, 1, 3)) (some (9, 1, 3)) (.next ([290400000000,
      2640000000000], [290400000000, 2640000000000]) (some (9, 1, 3)) (some (9, 1, 3))
      fan15Owner0Part2))))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_1 : ExcludedOn (model15.B 1 ++ [step15.q]) 9000000000000 (model15.caps 1)
    (model15.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_2 : ExcludedOn (model15.B 2 ++ [step15.q]) 9000000000000 (model15.caps 2)
    (model15.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8505000000000], [90000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([8100000000000, -9000000000000], [240000000000, 9000000000000]) (some
      (0, 4, 1)) (some (0, 4, 1)) (.next ([8760000000000, -9000000000000], [330000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([8250000000000, 0], [495000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([8010000000000, -9000000000000],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2025000000000, 0],
      [990000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([255000000000,
      -9000000000000], [240000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next
      ([2775000000000], [6315000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([750000000000],
      [8340000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([495000000000], [5730000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([495000000000], [7755000000000]) (some (0, 4, 1))
      (some (0, 4, 2)) (.next ([0, 0], [990000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4,
      2)) (.next ([-90000000000], [8595000000000]) (some (0, 4, 2)) (some (0, 4, 3)) (.next
      ([-240000000000, -9000000000000], [8340000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-330000000000, -9000000000000], [9090000000000, 0]) (some (0, 1, 3)) (some (4, 1, 3)) (.next
      ([-495000000000, -9000000000000], [8745000000000, 9000000000000]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([-990000000000, -9000000000000], [9000000000000, 0]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([-990000000000, -9000000000000], [3015000000000, 9000000000000]) (some (4, 1,
      3)) (some (4, 1, 3)) (.next ([-240000000000, -9000000000000], [495000000000, 0]) (some (4, 1,
      3)) (some (4, 1, 3)) (.next ([-6315000000000], [9090000000000]) (some (4, 1, 3)) (some (4, 1,
      3)) (.next ([-8340000000000], [9090000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-5730000000000], [6225000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-7755000000000], [8250000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_4 : ExcludedOn (model15.B 4 ++ [step15.q]) 9000000000000 (model15.caps 4)
    (model15.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8250000000000], [90000000000]) (some (3, 0, 2))
      (some (3, 1, 4)) (.next ([8250000000000], [660000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([7260000000000, -9000000000000], [1080000000000, 9000000000000]) (some (3, 1, 4))
      (some (3, 1, 4)) (.next ([7260000000000, -9000000000000], [1650000000000, 9000000000000])
      (some (3, 1, 4)) (some (3, 1, 4)) (.next ([990000000000, 9000000000000], [990000000000,
      9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([900000000000, 9000000000000],
      [7350000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([330000000000,
      9000000000000], [7920000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0,
      0], [990000000000, 9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-90000000000],
      [8340000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-660000000000], [8910000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1080000000000, -9000000000000], [8340000000000,
      0]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1650000000000, -9000000000000],
      [8910000000000, 0]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-990000000000, -9000000000000],
      [1980000000000, 18000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-7350000000000,
      9000000000000], [8250000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-7920000000000,
      9000000000000], [8250000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some (0, 2, 3))
      (some (0, 2, 3)) (some (0, 2, 3))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_5 : ExcludedOn (model15.B 5 ++ [step15.q]) 9000000000000 (model15.caps 5)
    (model15.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_6 : ExcludedOn (model15.B 6 ++ [step15.q]) 9000000000000 (model15.caps 6)
    (model15.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_7 : ExcludedOn (model15.B 7 ++ [step15.q]) 9000000000000 (model15.caps 7)
    (model15.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_8 : ExcludedOn (model15.B 8 ++ [step15.q]) 9000000000000 (model15.caps 8)
    (model15.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_9 : ExcludedOn (model15.B 9 ++ [step15.q]) 9000000000000 (model15.caps 9)
    (model15.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked15 : StepValid model15 9000000000000 step15 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded15_0
    · exact excluded15_1
    · exact excluded15_2
    · exact (hj rfl).elim
    · exact excluded15_4
    · exact excluded15_5
    · exact excluded15_6
    · exact excluded15_7
    · exact excluded15_8
    · exact excluded15_9
theorem next15 : model15.insert step15 = model16 := by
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

end Aown110000120000
end ConwaySoifer.Simplified.Certificates
