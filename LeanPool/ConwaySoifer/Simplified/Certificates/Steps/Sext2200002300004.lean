/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext220000230000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext2200002300004

/-!
# Sext 220000 230000 4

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext220000230000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext220000230000

theorem excluded32_0 : ExcludedOn (model32.B 0 ++ [step32.q]) 9000000000000 (model32.caps 0)
    (model32.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([6705000000000], [120000000000]) (some (10, 14,
      6)) (some (11, 14, 6)) (.next ([6705000000000], [201000000000]) (some (11, 14, 6)) (some (11,
      14, 6)) (.next ([1620000000000], [81000000000]) (some (11, 14, 6)) (some (11, 14, 6))
      fan32Owner0Part6))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded32_1 : ExcludedOn (model32.B 1 ++ [step32.q]) 9000000000000 (model32.caps 1)
    (model32.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_2 : ExcludedOn (model32.B 2 ++ [step32.q]) 9000000000000 (model32.caps 2)
    (model32.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_3 : ExcludedOn (model32.B 3 ++ [step32.q]) 9000000000000 (model32.caps 3)
    (model32.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([4215000000000], [30000000000]) (some (5, 0, 7))
      (some (6, 0, 7)) (.next ([3840000000000], [75000000000]) (some (6, 0, 7)) (some (6, 0, 7))
      (.next ([3465000000000], [75000000000]) (some (6, 0, 7)) (some (6, 0, 7)) fan32Owner3Part1))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded32_5 : ExcludedOn (model32.B 5 ++ [step32.q]) 9000000000000 (model32.caps 5)
    (model32.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_6 : ExcludedOn (model32.B 6 ++ [step32.q]) 9000000000000 (model32.caps 6)
    (model32.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_7 : ExcludedOn (model32.B 7 ++ [step32.q]) 9000000000000 (model32.caps 7)
    (model32.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_8 : ExcludedOn (model32.B 8 ++ [step32.q]) 9000000000000 (model32.caps 8)
    (model32.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_9 : ExcludedOn (model32.B 9 ++ [step32.q]) 9000000000000 (model32.caps 9)
    (model32.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked32 : StepValid model32 9000000000000 step32 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded32_0
    · exact excluded32_1
    · exact excluded32_2
    · exact excluded32_3
    · exact (hj rfl).elim
    · exact excluded32_5
    · exact excluded32_6
    · exact excluded32_7
    · exact excluded32_8
    · exact excluded32_9
theorem next32 : model32.insert step32 = model33 := by
  check_checkpoint_fields

theorem excluded33_0 : ExcludedOn (model33.B 0 ++ [step33.q]) 9000000000000 (model33.caps 0)
    (model33.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_1 : ExcludedOn (model33.B 1 ++ [step33.q]) 9000000000000 (model33.caps 1)
    (model33.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_2 : ExcludedOn (model33.B 2 ++ [step33.q]) 9000000000000 (model33.caps 2)
    (model33.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_3 : ExcludedOn (model33.B 3 ++ [step33.q]) 9000000000000 (model33.caps 3)
    (model33.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_4 : ExcludedOn (model33.B 4 ++ [step33.q]) 9000000000000 (model33.caps 4)
    (model33.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_5 : ExcludedOn (model33.B 5 ++ [step33.q]) 9000000000000 (model33.caps 5)
    (model33.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_6 : ExcludedOn (model33.B 6 ++ [step33.q]) 9000000000000 (model33.caps 6)
    (model33.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_8 : ExcludedOn (model33.B 8 ++ [step33.q]) 9000000000000 (model33.caps 8)
    (model33.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_9 : ExcludedOn (model33.B 9 ++ [step33.q]) 9000000000000 (model33.caps 9)
    (model33.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked33 : StepValid model33 9000000000000 step33 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded33_0
    · exact excluded33_1
    · exact excluded33_2
    · exact excluded33_3
    · exact excluded33_4
    · exact excluded33_5
    · exact excluded33_6
    · exact (hj rfl).elim
    · exact excluded33_8
    · exact excluded33_9
theorem next33 : model33.insert step33 = model34 := by
  check_checkpoint_fields

theorem excluded34_0 : ExcludedOn (model34.B 0 ++ [step34.q]) 9000000000000 (model34.caps 0)
    (model34.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([6705000000000], [120000000000]) (some (14, 2,
      6)) (some (14, 3, 6)) (.next ([6705000000000], [201000000000]) (some (14, 3, 6)) (some (14, 3,
      6)) (.next ([1620000000000], [81000000000]) (some (14, 3, 6)) (some (14, 3, 6))
      fan34Owner0Part6))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded34_2 : ExcludedOn (model34.B 2 ++ [step34.q]) 9000000000000 (model34.caps 2)
    (model34.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([6030000000000], [3195000000000]) (some (0, 0,
      4)) (some (0, 1, 4)) (.next ([2355000000000, 9000000000000], [1695000000000, -9000000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2355000000000], [3195000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([1980000000000, 9000000000000], [4050000000000, 0]) (some (0, 1, 4))
      (some (0, 4, 4)) (.next ([855000000000, 0], [3195000000000, -9000000000000]) (some (0, 4, 4))
      (some (0, 4, 4)) (.next ([855000000000], [5175000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([375000000000], [3675000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0],
      [3675000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-3195000000000], [9225000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-1695000000000, 9000000000000], [4050000000000, 0])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-3195000000000], [5550000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-4050000000000, 0], [6030000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-3195000000000, 9000000000000], [4050000000000, -9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-5175000000000], [6030000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-3675000000000], [4050000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.terminal (some (0, 4, 3)) (some (0, 4, 0)) (some (0, 4, 3))))))))))))))))))) (den :=
      9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded34_3 : ExcludedOn (model34.B 3 ++ [step34.q]) 9000000000000 (model34.caps 3)
    (model34.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_4 : ExcludedOn (model34.B 4 ++ [step34.q]) 9000000000000 (model34.caps 4)
    (model34.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_5 : ExcludedOn (model34.B 5 ++ [step34.q]) 9000000000000 (model34.caps 5)
    (model34.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_6 : ExcludedOn (model34.B 6 ++ [step34.q]) 9000000000000 (model34.caps 6)
    (model34.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_7 : ExcludedOn (model34.B 7 ++ [step34.q]) 9000000000000 (model34.caps 7)
    (model34.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5805000000000], [225000000000]) (some (0, 3, 1))
      (some (0, 3, 2)) (.next ([1980000000000, 9000000000000], [2070000000000, -9000000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3825000000000], [4050000000000, -9000000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3825000000000], [6030000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([0], [4050000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-225000000000], [6030000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-2070000000000,
      9000000000000], [4050000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-4050000000000,
      9000000000000], [7875000000000, -9000000000000]) (some (3, 3, 2)) (some (3, 3, 2)) (.next
      ([-6030000000000], [9855000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded34_8 : ExcludedOn (model34.B 8 ++ [step34.q]) 9000000000000 (model34.caps 8)
    (model34.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_9 : ExcludedOn (model34.B 9 ++ [step34.q]) 9000000000000 (model34.caps 9)
    (model34.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked34 : StepValid model34 9000000000000 step34 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded34_0
    · exact (hj rfl).elim
    · exact excluded34_2
    · exact excluded34_3
    · exact excluded34_4
    · exact excluded34_5
    · exact excluded34_6
    · exact excluded34_7
    · exact excluded34_8
    · exact excluded34_9
theorem next34 : model34.insert step34 = model35 := by
  check_checkpoint_fields

theorem excluded35_0 : ExcludedOn (model35.B 0 ++ [step35.q]) 9000000000000 (model35.caps 0)
    (model35.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([6705000000000], [120000000000]) (some (14, 2,
      6)) (some (14, 3, 6)) (.next ([6705000000000], [201000000000]) (some (14, 3, 6)) (some (14, 3,
      6)) (.next ([1620000000000], [81000000000]) (some (14, 3, 6)) (some (14, 3, 6))
      fan35Owner0Part6))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded35_2 : ExcludedOn (model35.B 2 ++ [step35.q]) 9000000000000 (model35.caps 2)
    (model35.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5940000000000], [3300000000000]) (some (0, 0,
      4)) (some (0, 1, 4)) (.next ([2355000000000, 9000000000000], [1695000000000, -9000000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2265000000000], [3300000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([1980000000000, 9000000000000], [4050000000000, 0]) (some (0, 1, 4))
      (some (0, 4, 4)) (.next ([750000000000, 0], [3210000000000, -9000000000000]) (some (0, 4, 4))
      (some (0, 4, 4)) (.next ([750000000000], [5190000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([375000000000], [3675000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0],
      [3675000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-3300000000000], [9240000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-1695000000000, 9000000000000], [4050000000000, 0])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-3300000000000], [5565000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-4050000000000, 0], [6030000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-3210000000000, 9000000000000], [3960000000000, -9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-5190000000000], [5940000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-3675000000000], [4050000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.terminal (some (0, 4, 3)) (some (0, 4, 0)) (some (0, 4, 3))))))))))))))))))) (den :=
      9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded35_3 : ExcludedOn (model35.B 3 ++ [step35.q]) 9000000000000 (model35.caps 3)
    (model35.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_4 : ExcludedOn (model35.B 4 ++ [step35.q]) 9000000000000 (model35.caps 4)
    (model35.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_5 : ExcludedOn (model35.B 5 ++ [step35.q]) 9000000000000 (model35.caps 5)
    (model35.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_6 : ExcludedOn (model35.B 6 ++ [step35.q]) 9000000000000 (model35.caps 6)
    (model35.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_7 : ExcludedOn (model35.B 7 ++ [step35.q]) 9000000000000 (model35.caps 7)
    (model35.ord 7) 0 1 100 := by
  apply ExclusionHint.sound (.split (0) (1) (2) (200) (.split (0) (1) (2) (400) (.witnessedFan
      (.next ([5700000000000], [240000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next
      ([1980000000000, 9000000000000], [2070000000000, -9000000000000]) (some (0, 3, 2)) (some (0,
      3, 2)) (.next ([3810000000000], [5940000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([0], [4050000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-240000000000],
      [5940000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-2070000000000, 9000000000000],
      [4050000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-5940000000000], [9750000000000])
      (some (3, 3, 2)) (some (3, 1, 2)) (.terminal (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1,
      2))))))))))) (.witnessedFan (.next ([5700000000000], [240000000000]) (some (0, 3, 1)) (some
      (0, 3, 2)) (.next ([1980000000000, 9000000000000], [2070000000000, -9000000000000]) (some (0,
      3, 2)) (some (0, 3, 2)) (.next ([3810000000000], [3960000000000, -9000000000000]) (some (0, 3,
      2)) (some (0, 3, 2)) (.next ([3810000000000], [5940000000000]) (some (0, 3, 2)) (some (0, 3,
      2)) (.next ([0], [4050000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-240000000000],
      [5940000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-2070000000000, 9000000000000],
      [4050000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-3960000000000, 9000000000000],
      [7770000000000, -9000000000000]) (some (3, 3, 2)) (some (3, 3, 2)) (.next ([-5940000000000],
      [9750000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2)))))))))))))) (.witnessedFan (.next ([5700000000000], [240000000000]) (some
      (0, 3, 1)) (some (0, 3, 2)) (.next ([1980000000000, 9000000000000], [2070000000000,
      -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3810000000000], [3960000000000,
      -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3810000000000], [5940000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0], [4050000000000]) (some (0, 3, 2)) (some (0, 3,
      2)) (.next ([-240000000000], [5940000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-2070000000000, 9000000000000], [4050000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next
      ([-3960000000000, 9000000000000], [7770000000000, -9000000000000]) (some (3, 3, 2)) (some (3,
      3, 2)) (.next ([-5940000000000], [9750000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal
      (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  decide +kernel

theorem excluded35_8 : ExcludedOn (model35.B 8 ++ [step35.q]) 9000000000000 (model35.caps 8)
    (model35.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_9 : ExcludedOn (model35.B 9 ++ [step35.q]) 9000000000000 (model35.caps 9)
    (model35.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked35 : StepValid model35 9000000000000 step35 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded35_0
    · exact (hj rfl).elim
    · exact excluded35_2
    · exact excluded35_3
    · exact excluded35_4
    · exact excluded35_5
    · exact excluded35_6
    · exact excluded35_7
    · exact excluded35_8
    · exact excluded35_9
theorem next35 : model35.insert step35 = model36 := by
  check_checkpoint_fields

theorem excluded36_0 : ExcludedOn (model36.B 0 ++ [step36.q]) 9000000000000 (model36.caps 0)
    (model36.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_1 : ExcludedOn (model36.B 1 ++ [step36.q]) 9000000000000 (model36.caps 1)
    (model36.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_2 : ExcludedOn (model36.B 2 ++ [step36.q]) 9000000000000 (model36.caps 2)
    (model36.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_3 : ExcludedOn (model36.B 3 ++ [step36.q]) 9000000000000 (model36.caps 3)
    (model36.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_4 : ExcludedOn (model36.B 4 ++ [step36.q]) 9000000000000 (model36.caps 4)
    (model36.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([1980000000000, -9000000000000], [1980000000000,
      9000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([4146000000000], [5250000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([2166000000000, 9000000000000], [3270000000000,
      -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1980000000000, 9000000000000],
      [4410000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1026000000000], [4224000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([186000000000], [5250000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([0], [4410000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-1980000000000, -9000000000000], [3960000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-5250000000000], [9396000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-3270000000000,
      9000000000000], [5436000000000]) (some (4, 1, 2)) (some (4, 1, 4)) (.next ([-4410000000000],
      [6390000000000, 9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-4224000000000],
      [5250000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-5250000000000], [5436000000000])
      (some (4, 1, 4)) (some (4, 2, 4)) (.terminal (some (4, 2, 4)) (some (0, 2, 4)) (some (4, 2,
      4))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded36_5 : ExcludedOn (model36.B 5 ++ [step36.q]) 9000000000000 (model36.caps 5)
    (model36.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_6 : ExcludedOn (model36.B 6 ++ [step36.q]) 9000000000000 (model36.caps 6)
    (model36.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_7 : ExcludedOn (model36.B 7 ++ [step36.q]) 9000000000000 (model36.caps 7)
    (model36.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_9 : ExcludedOn (model36.B 9 ++ [step36.q]) 9000000000000 (model36.caps 9)
    (model36.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked36 : StepValid model36 9000000000000 step36 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded36_0
    · exact excluded36_1
    · exact excluded36_2
    · exact excluded36_3
    · exact excluded36_4
    · exact excluded36_5
    · exact excluded36_6
    · exact excluded36_7
    · exact (hj rfl).elim
    · exact excluded36_9
theorem next36 : model36.insert step36 = model37 := by
  check_checkpoint_fields

theorem excluded37_0 : ExcludedOn (model37.B 0 ++ [step37.q]) 9000000000000 (model37.caps 0)
    (model37.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_1 : ExcludedOn (model37.B 1 ++ [step37.q]) 9000000000000 (model37.caps 1)
    (model37.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_2 : ExcludedOn (model37.B 2 ++ [step37.q]) 9000000000000 (model37.caps 2)
    (model37.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_3 : ExcludedOn (model37.B 3 ++ [step37.q]) 9000000000000 (model37.caps 3)
    (model37.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([4215000000000], [30000000000]) (some (5, 0, 3))
      (some (7, 0, 3)) (.next ([3840000000000], [75000000000]) (some (7, 0, 3)) (some (7, 0, 3))
      (.next ([3465000000000], [75000000000]) (some (7, 0, 3)) (some (7, 0, 3)) (.next
      ([4575000000000], [375000000000]) (some (7, 0, 3)) (some (7, 0, 3)) (.next ([4050000000000],
      [405000000000]) (some (7, 0, 3)) (some (7, 0, 3)) (.next ([3675000000000], [450000000000])
      (some (7, 0, 3)) (some (7, 0, 3)) (.next ([3300000000000], [450000000000]) (some (7, 0, 3))
      (some (7, 0, 3)) (.next ([4200000000000], [750000000000]) (some (7, 0, 3)) (some (7, 0, 3))
      (.next ([4875000000000], [1455000000000]) (some (7, 0, 3)) (some (7, 0, 3)) (.next
      ([4500000000000], [1665000000000]) (some (7, 0, 3)) (some (7, 0, 3)) (.next ([2790000000000],
      [2115000000000]) (some (7, 0, 3)) (some (7, 0, 3)) (.next ([210000000000], [165000000000])
      (some (7, 0, 3)) (some (7, 0, 3)) (.next ([2640000000000, 9000000000000], [2235000000000,
      -9000000000000]) (some (7, 0, 3)) (some (7, 0, 4)) (.next ([2430000000000, 9000000000000],
      [2070000000000, -9000000000000]) (some (7, 0, 4)) (some (7, 0, 4)) (.next ([2460000000000],
      [2490000000000]) (some (7, 0, 4)) (some (7, 0, 5)) (.next ([2085000000000], [2865000000000])
      (some (7, 0, 5)) (some (7, 0, 5)) (.next ([1980000000000, 9000000000000], [4905000000000])
      (some (7, 0, 5)) (some (7, 0, 5)) (.next ([1605000000000, 9000000000000], [4950000000000])
      (some (7, 0, 5)) (some (7, 0, 5)) (.next ([1230000000000, 9000000000000], [4950000000000])
      (some (7, 0, 5)) (some (7, 0, 5)) (.next ([660000000000], [4215000000000]) (some (7, 0, 5))
      (some (7, 0, 5)) (.next ([45000000000], [330000000000]) (some (7, 0, 5)) (some (7, 0, 5))
      (.next ([450000000000], [4050000000000]) (some (7, 0, 5)) (some (7, 1, 5)) (.next
      ([45000000000], [705000000000]) (some (7, 1, 5)) (some (7, 1, 5))
      fan37Owner3Part0)))))))))))))))))))))))) (den := 9000000000000) (fuel
      := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded37_4 : ExcludedOn (model37.B 4 ++ [step37.q]) 9000000000000 (model37.caps 4)
    (model37.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_5 : ExcludedOn (model37.B 5 ++ [step37.q]) 9000000000000 (model37.caps 5)
    (model37.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_6 : ExcludedOn (model37.B 6 ++ [step37.q]) 9000000000000 (model37.caps 6)
    (model37.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_7 : ExcludedOn (model37.B 7 ++ [step37.q]) 9000000000000 (model37.caps 7)
    (model37.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_9 : ExcludedOn (model37.B 9 ++ [step37.q]) 9000000000000 (model37.caps 9)
    (model37.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked37 : StepValid model37 9000000000000 step37 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded37_0
    · exact excluded37_1
    · exact excluded37_2
    · exact excluded37_3
    · exact excluded37_4
    · exact excluded37_5
    · exact excluded37_6
    · exact excluded37_7
    · exact (hj rfl).elim
    · exact excluded37_9
theorem next37 : model37.insert step37 = model38 := by
  check_checkpoint_fields

theorem excluded38_0 : ExcludedOn (model38.B 0 ++ [step38.q]) 9000000000000 (model38.caps 0)
    (model38.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_1 : ExcludedOn (model38.B 1 ++ [step38.q]) 9000000000000 (model38.caps 1)
    (model38.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_2 : ExcludedOn (model38.B 2 ++ [step38.q]) 9000000000000 (model38.caps 2)
    (model38.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_4 : ExcludedOn (model38.B 4 ++ [step38.q]) 9000000000000 (model38.caps 4)
    (model38.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([4041000000000], [1395000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([3855000000000], [4410000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([2166000000000, 9000000000000], [3270000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([1980000000000, 9000000000000], [4410000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([1026000000000], [4224000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([186000000000], [5250000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0],
      [4410000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-1395000000000], [5436000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-4410000000000], [8265000000000]) (some (0, 1, 2))
      (some (0, 1, 4)) (.next ([-3270000000000, 9000000000000], [5436000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-4410000000000], [6390000000000, 9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-4224000000000], [5250000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([-5250000000000], [5436000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.terminal (some
      (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))) (den := 9000000000000) (fuel :=
      12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded38_5 : ExcludedOn (model38.B 5 ++ [step38.q]) 9000000000000 (model38.caps 5)
    (model38.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_6 : ExcludedOn (model38.B 6 ++ [step38.q]) 9000000000000 (model38.caps 6)
    (model38.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_7 : ExcludedOn (model38.B 7 ++ [step38.q]) 9000000000000 (model38.caps 7)
    (model38.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_8 : ExcludedOn (model38.B 8 ++ [step38.q]) 9000000000000 (model38.caps 8)
    (model38.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([3030000000000], [2115000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([5145000000000], [3855000000000]) (some (0, 1, 2)) (some (0, 1,
      2)) (.next ([1845000000000], [5040000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([105000000000], [3855000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0],
      [5040000000000]) (some (0, 1, 2)) (some (0, 3, 2)) (.next ([-2115000000000], [5145000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-3855000000000], [9000000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([-5040000000000], [6885000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-3855000000000], [3960000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded38_9 : ExcludedOn (model38.B 9 ++ [step38.q]) 9000000000000 (model38.caps 9)
    (model38.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked38 : StepValid model38 9000000000000 step38 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded38_0
    · exact excluded38_1
    · exact excluded38_2
    · exact (hj rfl).elim
    · exact excluded38_4
    · exact excluded38_5
    · exact excluded38_6
    · exact excluded38_7
    · exact excluded38_8
    · exact excluded38_9
theorem next38 : model38.insert step38 = model39 := by
  check_checkpoint_fields

theorem excluded39_0 : ExcludedOn (model39.B 0 ++ [step39.q]) 9000000000000 (model39.caps 0)
    (model39.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_1 : ExcludedOn (model39.B 1 ++ [step39.q]) 9000000000000 (model39.caps 1)
    (model39.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_2 : ExcludedOn (model39.B 2 ++ [step39.q]) 9000000000000 (model39.caps 2)
    (model39.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_4 : ExcludedOn (model39.B 4 ++ [step39.q]) 9000000000000 (model39.caps 4)
    (model39.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([3750000000000], [186000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([5064000000000], [2910000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([1500000000000], [1584000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([2166000000000, 9000000000000], [3270000000000, -9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1980000000000, 9000000000000], [4410000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1500000000000], [3564000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([1026000000000], [4224000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([186000000000], [5250000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0],
      [4410000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-186000000000], [3936000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2910000000000], [7974000000000]) (some (0, 1, 2))
      (some (0, 1, 4)) (.next ([-1584000000000, 9000000000000], [3084000000000, -9000000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3270000000000, 9000000000000], [5436000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-4410000000000], [6390000000000, 9000000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3564000000000], [5064000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-4224000000000], [5250000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([-5250000000000], [5436000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.terminal (some
      (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))))) (den := 9000000000000) (fuel
      := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded39_5 : ExcludedOn (model39.B 5 ++ [step39.q]) 9000000000000 (model39.caps 5)
    (model39.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_6 : ExcludedOn (model39.B 6 ++ [step39.q]) 9000000000000 (model39.caps 6)
    (model39.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_7 : ExcludedOn (model39.B 7 ++ [step39.q]) 9000000000000 (model39.caps 7)
    (model39.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_8 : ExcludedOn (model39.B 8 ++ [step39.q]) 9000000000000 (model39.caps 8)
    (model39.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_9 : ExcludedOn (model39.B 9 ++ [step39.q]) 9000000000000 (model39.caps 9)
    (model39.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked39 : StepValid model39 9000000000000 step39 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded39_0
    · exact excluded39_1
    · exact excluded39_2
    · exact (hj rfl).elim
    · exact excluded39_4
    · exact excluded39_5
    · exact excluded39_6
    · exact excluded39_7
    · exact excluded39_8
    · exact excluded39_9
theorem next39 : model39.insert step39 = model40 := by
  check_checkpoint_fields

end Sext220000230000
end ConwaySoifer.Simplified.Certificates
