/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown210000220000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown2100002200004

/-!
# Aown 210000 220000 4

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown210000220000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown210000220000

theorem excluded32_0 : ExcludedOn (model32.B 0 ++ [step32.q]) 9000000000000 (model32.caps 0)
    (model32.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5280000000000], [225000000000]) (some (11, 1,
      5)) (some (11, 2, 5)) (.next ([1635000000000], [120000000000]) (some (11, 2, 5)) (some (11, 2,
      5)) (.next ([1380000000000], [255000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan32Owner0Part3))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded32_1 : ExcludedOn (model32.B 1 ++ [step32.q]) 9000000000000 (model32.caps 1)
    (model32.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_2 : ExcludedOn (model32.B 2 ++ [step32.q]) 9000000000000 (model32.caps 2)
    (model32.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([360000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (5, 5, 2)) (.next ([7380000000000], [2550000000000])
      (some (5, 5, 2)) (some (5, 5, 2)) (.next ([7110000000000], [2820000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) fan32Owner2Part0)))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide)
      0 1
      100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded32_4 : ExcludedOn (model32.B 4 ++ [step32.q]) 9000000000000 (model32.caps 4)
    (model32.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_5 : ExcludedOn (model32.B 5 ++ [step32.q]) 9000000000000 (model32.caps 5)
    (model32.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_6 : ExcludedOn (model32.B 6 ++ [step32.q]) 9000000000000 (model32.caps 6)
    (model32.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_7 : ExcludedOn (model32.B 7 ++ [step32.q]) 9000000000000 (model32.caps 7)
    (model32.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_8 : ExcludedOn (model32.B 8 ++ [step32.q]) 9000000000000 (model32.caps 8)
    (model32.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded32_9 : ExcludedOn (model32.B 9 ++ [step32.q]) 9000000000000 (model32.caps 9)
    (model32.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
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
    · exact (hj rfl).elim
    · exact excluded32_4
    · exact excluded32_5
    · exact excluded32_6
    · exact excluded32_7
    · exact excluded32_8
    · exact excluded32_9
theorem next32 : model32.insert step32 = model33 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded33_1 : ExcludedOn (model33.B 1 ++ [step33.q]) 9000000000000 (model33.caps 1)
    (model33.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([7560000000000, 9000000000000], [1110000000000,
      -9000000000000]) none none (.next ([1260000000000, 0], [255000000000, 9000000000000]) (some
      (4, 2, 3)) (some (4, 2, 3)) (.next ([5295000000000], [1740000000000]) (some (4, 2, 3)) (some
      (4, 2, 3)) (.next ([3780000000000, -9000000000000], [3000000000000, 0]) (some (4, 2, 3)) (some
      (4, 2, 3)) (.next ([1890000000000, 9000000000000], [1890000000000, 9000000000000]) (some (4,
      2, 3)) (some (4, 2, 3)) (.next ([1890000000000, 9000000000000], [2835000000000,
      -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([630000000000, 9000000000000],
      [1635000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([1635000000000], [4350000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([945000000000], [7725000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([0], [6615000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-1110000000000, 9000000000000], [8670000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-255000000000, -9000000000000], [1515000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-1740000000000], [7035000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-3000000000000, 0], [6780000000000, -9000000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-1890000000000, -9000000000000], [3780000000000, 18000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-2835000000000, 9000000000000], [4725000000000, 0]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-1635000000000], [2265000000000, 9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-4350000000000], [5985000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-7725000000000], [8670000000000]) (some (4, 2, 3)) none (.terminal none none
      none))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded33_2 : ExcludedOn (model33.B 2 ++ [step33.q]) 9000000000000 (model33.caps 2)
    (model33.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([360000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) (.next ([4275000000000, 0], [2115000000000,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4050000000000], [2370000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([3780000000000], [2640000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([3780000000000, -9000000000000], [3000000000000, 0]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([1110000000000, -9000000000000], [2220000000000, 9000000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([855000000000], [2250000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) fan33Owner2Part0)))))))) (den :=
      9000000000000) (fuel := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded33_3 : ExcludedOn (model33.B 3 ++ [step33.q]) 9000000000000 (model33.caps 3)
    (model33.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([3330000000000], [180000000000]) (some (2, 0, 4))
      (some (3, 0, 4)) (.next ([3000000000000], [330000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([5820000000000], [1890000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([2490000000000], [3000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([3330000000000], [6000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([1110000000000,
      -9000000000000], [2220000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([1440000000000, -9000000000000], [7890000000000, 9000000000000]) (some (3, 0, 4)) (some (3,
      1, 4)) (.next ([330000000000], [5670000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [1890000000000, 9000000000000]) (some (3, 1, 4)) (some (3, 4, 4)) (.next ([-180000000000],
      [3510000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-330000000000], [3330000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1890000000000, -9000000000000], [7710000000000,
      9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-3000000000000], [5490000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-6000000000000], [9330000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-2220000000000, -9000000000000], [3330000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-7890000000000, -9000000000000], [9330000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5670000000000], [6000000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded33_4 : ExcludedOn (model33.B 4 ++ [step33.q]) 9000000000000 (model33.caps 4)
    (model33.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_5 : ExcludedOn (model33.B 5 ++ [step33.q]) 9000000000000 (model33.caps 5)
    (model33.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_6 : ExcludedOn (model33.B 6 ++ [step33.q]) 9000000000000 (model33.caps 6)
    (model33.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_7 : ExcludedOn (model33.B 7 ++ [step33.q]) 9000000000000 (model33.caps 7)
    (model33.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_8 : ExcludedOn (model33.B 8 ++ [step33.q]) 9000000000000 (model33.caps 8)
    (model33.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded33_9 : ExcludedOn (model33.B 9 ++ [step33.q]) 9000000000000 (model33.caps 9)
    (model33.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked33 : StepValid model33 9000000000000 step33 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded33_1
    · exact excluded33_2
    · exact excluded33_3
    · exact excluded33_4
    · exact excluded33_5
    · exact excluded33_6
    · exact excluded33_7
    · exact excluded33_8
    · exact excluded33_9
theorem next33 : model33.insert step33 = model34 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded34_0 : ExcludedOn (model34.B 0 ++ [step34.q]) 9000000000000 (model34.caps 0)
    (model34.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 7 9) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_1 : ExcludedOn (model34.B 1 ++ [step34.q]) 9000000000000 (model34.caps 1)
    (model34.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_2 : ExcludedOn (model34.B 2 ++ [step34.q]) 9000000000000 (model34.caps 2)
    (model34.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_3 : ExcludedOn (model34.B 3 ++ [step34.q]) 9000000000000 (model34.caps 3)
    (model34.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_4 : ExcludedOn (model34.B 4 ++ [step34.q]) 9000000000000 (model34.caps 4)
    (model34.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5100000000000], [225000000000]) (some (3, 0, 5))
      (some (3, 1, 5)) (.next ([4275000000000], [225000000000]) (some (3, 1, 5)) (some (3, 1, 5))
      (.next ([7500000000000], [1155000000000]) (some (3, 1, 5)) (some (3, 1, 5))
      fan34Owner4Part0)))) (den := 9000000000000)
      (fuel := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded34_6 : ExcludedOn (model34.B 6 ++ [step34.q]) 9000000000000 (model34.caps 6)
    (model34.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_7 : ExcludedOn (model34.B 7 ++ [step34.q]) 9000000000000 (model34.caps 7)
    (model34.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_8 : ExcludedOn (model34.B 8 ++ [step34.q]) 9000000000000 (model34.caps 8)
    (model34.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded34_9 : ExcludedOn (model34.B 9 ++ [step34.q]) 9000000000000 (model34.caps 9)
    (model34.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked34 : StepValid model34 9000000000000 step34 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded34_0
    · exact excluded34_1
    · exact excluded34_2
    · exact excluded34_3
    · exact excluded34_4
    · exact (hj rfl).elim
    · exact excluded34_6
    · exact excluded34_7
    · exact excluded34_8
    · exact excluded34_9
theorem next34 : model34.insert step34 = model35 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded35_1 : ExcludedOn (model35.B 1 ++ [step35.q]) 9000000000000 (model35.caps 1)
    (model35.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([6750000000000], [225000000000]) none none (.next
      ([6390000000000, 9000000000000], [360000000000, -9000000000000]) none none (.next
      ([1260000000000, 0], [255000000000, 9000000000000]) none none (.next ([2610000000000,
      -9000000000000], [2250000000000, 0]) none none (.next ([1890000000000, 9000000000000],
      [1890000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([1890000000000,
      9000000000000], [2835000000000, -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([630000000000, 9000000000000], [1635000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([1635000000000], [4350000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([0],
      [6615000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-225000000000],
      [6975000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-360000000000, 9000000000000],
      [6750000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-255000000000, -9000000000000],
      [1515000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-2250000000000, 0],
      [4860000000000, -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-1890000000000,
      -9000000000000], [3780000000000, 18000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-2835000000000, 9000000000000], [4725000000000, 0]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-1635000000000], [2265000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-4350000000000], [5985000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.terminal (some (4, 2,
      3)) none none))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded35_2 : ExcludedOn (model35.B 2 ++ [step35.q]) 9000000000000 (model35.caps 2)
    (model35.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([2250000000000], [225000000000]) (some (0, 5, 1))
      (some (0, 5, 2)) (.next ([7380000000000, 0], [1260000000000, 9000000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([7110000000000, 0], [1530000000000, 9000000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([7110000000000, -9000000000000], [1890000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4275000000000, 0], [2115000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([2880000000000], [1620000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([2850000000000], [1650000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([2610000000000], [1890000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([2610000000000, -9000000000000], [2250000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2))
      fan35Owner2Part0)))))))))) (den := 9000000000000) (fuel := 12) (by as_aux_lemma => decide)
      0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded35_3 : ExcludedOn (model35.B 3 ++ [step35.q]) 9000000000000 (model35.caps 3)
    (model35.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_4 : ExcludedOn (model35.B 4 ++ [step35.q]) 9000000000000 (model35.caps 4)
    (model35.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_5 : ExcludedOn (model35.B 5 ++ [step35.q]) 9000000000000 (model35.caps 5)
    (model35.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_6 : ExcludedOn (model35.B 6 ++ [step35.q]) 9000000000000 (model35.caps 6)
    (model35.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_7 : ExcludedOn (model35.B 7 ++ [step35.q]) 9000000000000 (model35.caps 7)
    (model35.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_8 : ExcludedOn (model35.B 8 ++ [step35.q]) 9000000000000 (model35.caps 8)
    (model35.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded35_9 : ExcludedOn (model35.B 9 ++ [step35.q]) 9000000000000 (model35.caps 9)
    (model35.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked35 : StepValid model35 9000000000000 step35 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded35_1
    · exact excluded35_2
    · exact excluded35_3
    · exact excluded35_4
    · exact excluded35_5
    · exact excluded35_6
    · exact excluded35_7
    · exact excluded35_8
    · exact excluded35_9
theorem next35 : model35.insert step35 = model36 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded36_1 : ExcludedOn (model36.B 1 ++ [step36.q]) 9000000000000 (model36.caps 1)
    (model36.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5670000000000, 9000000000000], [360000000000,
      -9000000000000]) none none (.next ([6030000000000], [945000000000]) none none (.next
      ([1260000000000, 0], [255000000000, 9000000000000]) none none (.next ([3405000000000],
      [990000000000]) none none (.next ([1890000000000, 9000000000000], [1890000000000,
      9000000000000]) none none (.next ([1890000000000, -9000000000000], [2250000000000, 0]) (some
      (4, 2, 3)) (some (4, 2, 3)) (.next ([1890000000000, 9000000000000], [2835000000000,
      -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([630000000000, 9000000000000],
      [1635000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([1635000000000], [4350000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([0], [6615000000000, 9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-360000000000, 9000000000000], [6030000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-945000000000], [6975000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-255000000000, -9000000000000], [1515000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-990000000000], [4395000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-1890000000000, -9000000000000], [3780000000000, 18000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-2250000000000, 0], [4140000000000, -9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-2835000000000, 9000000000000], [4725000000000, 0]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-1635000000000], [2265000000000, 9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-4350000000000], [5985000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.terminal (some (4, 2, 3)) none none))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded36_2 : ExcludedOn (model36.B 2 ++ [step36.q]) 9000000000000 (model36.caps 2)
    (model36.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([360000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) (.next ([4275000000000, 0], [2115000000000,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([1530000000000], [945000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([2160000000000], [1620000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([2850000000000], [2370000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([1890000000000], [1890000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([1890000000000, -9000000000000], [2250000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2))
      fan36Owner2Part0)))))))) (den := 9000000000000) (fuel := 12) (by as_aux_lemma => decide) 0
      1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded36_3 : ExcludedOn (model36.B 3 ++ [step36.q]) 9000000000000 (model36.caps 3)
    (model36.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_4 : ExcludedOn (model36.B 4 ++ [step36.q]) 9000000000000 (model36.caps 4)
    (model36.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_5 : ExcludedOn (model36.B 5 ++ [step36.q]) 9000000000000 (model36.caps 5)
    (model36.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_6 : ExcludedOn (model36.B 6 ++ [step36.q]) 9000000000000 (model36.caps 6)
    (model36.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_7 : ExcludedOn (model36.B 7 ++ [step36.q]) 9000000000000 (model36.caps 7)
    (model36.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_8 : ExcludedOn (model36.B 8 ++ [step36.q]) 9000000000000 (model36.caps 8)
    (model36.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded36_9 : ExcludedOn (model36.B 9 ++ [step36.q]) 9000000000000 (model36.caps 9)
    (model36.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked36 : StepValid model36 9000000000000 step36 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded36_1
    · exact excluded36_2
    · exact excluded36_3
    · exact excluded36_4
    · exact excluded36_5
    · exact excluded36_6
    · exact excluded36_7
    · exact excluded36_8
    · exact excluded36_9
theorem next36 : model36.insert step36 = model37 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded37_0 : ExcludedOn (model37.B 0 ++ [step37.q]) 9000000000000 (model37.caps 0)
    (model37.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 10) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_1 : ExcludedOn (model37.B 1 ++ [step37.q]) 9000000000000 (model37.caps 1)
    (model37.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_2 : ExcludedOn (model37.B 2 ++ [step37.q]) 9000000000000 (model37.caps 2)
    (model37.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_3 : ExcludedOn (model37.B 3 ++ [step37.q]) 9000000000000 (model37.caps 3)
    (model37.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_4 : ExcludedOn (model37.B 4 ++ [step37.q]) 9000000000000 (model37.caps 4)
    (model37.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_6 : ExcludedOn (model37.B 6 ++ [step37.q]) 9000000000000 (model37.caps 6)
    (model37.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5670000000000], [330000000000]) (some (3, 4, 1))
      (some (3, 4, 2)) (.next ([5220000000000], [5115000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([4890000000000], [5250000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([135000000000], [195000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([1890000000000,
      9000000000000], [5865000000000]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([750000000000, 0],
      [2580000000000, -9000000000000]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([1560000000000,
      9000000000000], [6000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([750000000000],
      [4470000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [1890000000000,
      9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-330000000000], [6000000000000])
      (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-5115000000000], [10335000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([-5250000000000], [10140000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([-195000000000], [330000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-5865000000000, 0], [7755000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 3)) (.next
      ([-2580000000000, 9000000000000], [3330000000000, -9000000000000]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([-6000000000000, 0], [7560000000000, 9000000000000]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([-4470000000000], [5220000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.terminal
      (some (4, 1, 3)) (some (4, 1, 3)) (some (4, 1, 3))))))))))))))))))))) (den := 9000000000000)
      (fuel := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded37_7 : ExcludedOn (model37.B 7 ++ [step37.q]) 9000000000000 (model37.caps 7)
    (model37.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_8 : ExcludedOn (model37.B 8 ++ [step37.q]) 9000000000000 (model37.caps 8)
    (model37.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded37_9 : ExcludedOn (model37.B 9 ++ [step37.q]) 9000000000000 (model37.caps 9)
    (model37.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5598000000000], [750000000000]) (some (4, 0, 1))
      (some (4, 1, 2)) (.next ([3708000000000, -9000000000000], [750000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([3402000000000], [1068000000000]) (some (4, 1, 2)) (some (4, 1, 3))
      (.next ([4530000000000, 0], [3330000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([4530000000000], [5220000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([2640000000000, -9000000000000], [5220000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([1140000000000, 9000000000000], [4458000000000, -9000000000000]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([0, 0], [1890000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-750000000000], [6348000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-750000000000], [4458000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-1068000000000], [4470000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-3330000000000,
      9000000000000], [7860000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1, 4)) (.next
      ([-5220000000000], [9750000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-5220000000000], [7860000000000, -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-4458000000000, 9000000000000], [5598000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4))
      (.terminal (some (0, 1, 4)) (some (0, 1, 4)) (some (0, 1, 4))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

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
    · exact (hj rfl).elim
    · exact excluded37_6
    · exact excluded37_7
    · exact excluded37_8
    · exact excluded37_9
theorem next37 : model37.insert step37 = model38 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded38_1 : ExcludedOn (model38.B 1 ++ [step38.q]) 9000000000000 (model38.caps 1)
    (model38.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([1695000000000], [45000000000]) none none (.next
      ([1260000000000, 0], [255000000000, 9000000000000]) none none (.next ([2220000000000,
      9000000000000], [1110000000000, -9000000000000]) none none (.next ([1890000000000,
      9000000000000], [1890000000000, 9000000000000]) none none (.next ([1440000000000,
      -9000000000000], [1560000000000, 9000000000000]) none none (.next ([3330000000000],
      [4395000000000]) none none (.next ([1890000000000, 9000000000000], [2835000000000,
      -9000000000000]) none none (.next ([630000000000, 9000000000000], [1635000000000]) none none
      (.next ([1635000000000], [4350000000000]) none none (.next ([0], [6615000000000,
      9000000000000]) none none (.next ([-45000000000], [1740000000000]) (some (4, 2, 3)) (some (4,
      2, 3)) (.next ([-255000000000, -9000000000000], [1515000000000, 9000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-1110000000000, 9000000000000], [3330000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-1890000000000, -9000000000000], [3780000000000,
      18000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-1560000000000, -9000000000000],
      [3000000000000, 0]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-4395000000000],
      [7725000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-2835000000000, 9000000000000],
      [4725000000000, 0]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-1635000000000],
      [2265000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-4350000000000],
      [5985000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.terminal (some (4, 2, 3)) none
      none))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded38_2 : ExcludedOn (model38.B 2 ++ [step38.q]) 9000000000000 (model38.caps 2)
    (model38.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([360000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) (.next ([3225000000000], [1170000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4275000000000, 0], [2115000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([360000000000, -9000000000000], [270000000000,
      9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([3600000000000], [5070000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) fan38Owner2Part0)))))) (den :=
      9000000000000) (fuel := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded38_3 : ExcludedOn (model38.B 3 ++ [step38.q]) 9000000000000 (model38.caps 3)
    (model38.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_4 : ExcludedOn (model38.B 4 ++ [step38.q]) 9000000000000 (model38.caps 4)
    (model38.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_5 : ExcludedOn (model38.B 5 ++ [step38.q]) 9000000000000 (model38.caps 5)
    (model38.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_6 : ExcludedOn (model38.B 6 ++ [step38.q]) 9000000000000 (model38.caps 6)
    (model38.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5670000000000], [330000000000]) (some (4, 0, 1))
      (some (4, 0, 2)) (.next ([7890000000000, 9000000000000], [1440000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([6000000000000], [3330000000000]) (some (4, 0, 2))
      (some (4, 0, 2)) (.next ([135000000000], [195000000000]) (some (4, 0, 2)) (some (4, 0, 2))
      (.next ([1890000000000, 9000000000000], [5865000000000]) (some (4, 0, 2)) (some (4, 0, 2))
      (.next ([1560000000000, 9000000000000], [6000000000000]) (some (4, 0, 2)) (some (4, 0, 2))
      (.next ([330000000000], [3000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([135000000000], [3330000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0],
      [1890000000000, 9000000000000]) (some (4, 0, 2)) (some (4, 0, 4)) (.next ([-330000000000],
      [6000000000000]) (some (4, 0, 4)) (some (4, 1, 4)) (.next ([-1440000000000, 9000000000000],
      [9330000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-3330000000000], [9330000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-195000000000], [330000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-5865000000000, 0], [7755000000000, 9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-6000000000000, 0], [7560000000000, 9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-3000000000000], [3330000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([-3330000000000], [3465000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some
      (0, 1, 4)) (some (0, 1, 4)) (some (0, 1, 4))))))))))))))))))))) (den := 9000000000000) (fuel
      := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded38_7 : ExcludedOn (model38.B 7 ++ [step38.q]) 9000000000000 (model38.caps 7)
    (model38.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_8 : ExcludedOn (model38.B 8 ++ [step38.q]) 9000000000000 (model38.caps 8)
    (model38.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded38_9 : ExcludedOn (model38.B 9 ++ [step38.q]) 9000000000000 (model38.caps 9)
    (model38.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked38 : StepValid model38 9000000000000 step38 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded38_1
    · exact excluded38_2
    · exact excluded38_3
    · exact excluded38_4
    · exact excluded38_5
    · exact excluded38_6
    · exact excluded38_7
    · exact excluded38_8
    · exact excluded38_9
theorem next38 : model38.insert step38 = model39 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded39_1 : ExcludedOn (model39.B 1 ++ [step39.q]) 9000000000000 (model39.caps 1)
    (model39.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([2790000000000, 9000000000000], [540000000000,
      -9000000000000]) none none (.next ([1260000000000, 0], [255000000000, 9000000000000]) none
      none (.next ([1440000000000, -9000000000000], [990000000000, 9000000000000]) none none (.next
      ([1890000000000, 9000000000000], [1890000000000, 9000000000000]) none none (.next
      ([3330000000000], [3825000000000]) none none (.next ([1890000000000, 9000000000000],
      [2835000000000, -9000000000000]) none none (.next ([525000000000], [1170000000000]) none none
      (.next ([630000000000, 9000000000000], [1635000000000]) none none (.next ([1635000000000],
      [4350000000000]) none none (.next ([0], [6615000000000, 9000000000000]) none none (.next
      ([-540000000000, 9000000000000], [3330000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-255000000000, -9000000000000], [1515000000000, 9000000000000]) (some (4, 2, 3)) (some (4,
      2, 3)) (.next ([-990000000000, -9000000000000], [2430000000000, 0]) (some (4, 2, 3)) (some (4,
      2, 3)) (.next ([-1890000000000, -9000000000000], [3780000000000, 18000000000000]) (some (4, 2,
      3)) (some (4, 2, 3)) (.next ([-3825000000000], [7155000000000]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-2835000000000, 9000000000000], [4725000000000, 0]) (some (4, 2, 3)) (some (4, 2,
      3)) (.next ([-1170000000000], [1695000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-1635000000000], [2265000000000, 9000000000000]) (some (4, 2, 3)) none (.next
      ([-4350000000000], [5985000000000]) none none (.terminal none none none)))))))))))))))))))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded39_2 : ExcludedOn (model39.B 2 ++ [step39.q]) 9000000000000 (model39.caps 2)
    (model39.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([360000000000, -9000000000000], [0,
      9000000000000]) (some (0, 5, 1)) (some (0, 5, 2)) (.next ([2655000000000], [1170000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([4275000000000, 0], [2115000000000, 9000000000000])
      (some (0, 5, 2)) (some (0, 5, 2)) (.next ([1080000000000], [720000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([1440000000000, -9000000000000], [990000000000, 9000000000000]) (some
      (0, 5, 2)) (some (0, 5, 2)) (.next ([1080000000000], [990000000000]) (some (0, 5, 2)) (some
      (0, 5, 2)) (.next ([3030000000000], [5070000000000]) (some (0, 5, 2)) (some (0, 5, 2))
      fan39Owner2Part0)))))))) (den := 9000000000000) (fuel := 12) (by as_aux_lemma => decide) 0
      1 100 (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded39_3 : ExcludedOn (model39.B 3 ++ [step39.q]) 9000000000000 (model39.caps 3)
    (model39.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_4 : ExcludedOn (model39.B 4 ++ [step39.q]) 9000000000000 (model39.caps 4)
    (model39.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_5 : ExcludedOn (model39.B 5 ++ [step39.q]) 9000000000000 (model39.caps 5)
    (model39.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_6 : ExcludedOn (model39.B 6 ++ [step39.q]) 9000000000000 (model39.caps 6)
    (model39.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_7 : ExcludedOn (model39.B 7 ++ [step39.q]) 9000000000000 (model39.caps 7)
    (model39.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_8 : ExcludedOn (model39.B 8 ++ [step39.q]) 9000000000000 (model39.caps 8)
    (model39.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded39_9 : ExcludedOn (model39.B 9 ++ [step39.q]) 9000000000000 (model39.caps 9)
    (model39.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked39 : StepValid model39 9000000000000 step39 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded39_1
    · exact excluded39_2
    · exact excluded39_3
    · exact excluded39_4
    · exact excluded39_5
    · exact excluded39_6
    · exact excluded39_7
    · exact excluded39_8
    · exact excluded39_9
theorem next39 : model39.insert step39 = model40 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

end Aown210000220000
end ConwaySoifer.Simplified.Certificates
