/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown170000180000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1700001800005

/-!
# Aown 170000 180000 5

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown170000180000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown170000180000

theorem excluded40_0 : ExcludedOn (model40.B 0 ++ [step40.q]) 9000000000000 (model40.caps 0)
    (model40.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([7005000000000], [15000000000]) (some (9, 1, 11))
      (some (9, 2, 11)) (.next ([6870000000000], [135000000000]) (some (9, 2, 11)) (some (9, 2, 11))
      (.next ([7005000000000], [240000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([5790000000000], [210000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([7005000000000],
      [375000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([5370000000000], [375000000000])
      (some (9, 2, 11)) (some (9, 2, 11)) (.next ([7740000000000], [615000000000]) (some (9, 2, 11))
      (some (9, 2, 11)) (.next ([7740000000000], [750000000000]) (some (9, 2, 11)) (some (9, 2, 11))
      (.next ([6885000000000], [705000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([1260000000000], [135000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([6750000000000],
      [840000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([120000000000], [15000000000])
      (some (9, 2, 11)) (some (9, 2, 11)) (.next ([6630000000000], [1125000000000]) (some (9, 2,
      11)) (some (9, 2, 11)) (.next ([6495000000000], [1260000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([7365000000000], [1500000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([5985000000000], [1230000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([5865000000000], [1215000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([7230000000000], [1635000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([3465000000000], [855000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([3120000000000],
      [855000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next ([5730000000000], [1650000000000])
      (some (9, 2, 11)) (some (9, 2, 11)) fan40Owner0Part3))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded40_1 : ExcludedOn (model40.B 1 ++ [step40.q]) 9000000000000 (model40.caps 1)
    (model40.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([615000000000, -9000000000000], [405000000000,
      9000000000000]) none none (.next ([1530000000000, 9000000000000], [1530000000000,
      9000000000000]) none none (.next ([2145000000000], [3615000000000]) none none (.next
      ([1530000000000, 9000000000000], [3210000000000, -9000000000000]) none none (.next
      ([510000000000, 9000000000000], [2145000000000]) none none (.next ([0], [6270000000000,
      9000000000000]) none none (.next ([-405000000000, -9000000000000], [1020000000000, 0]) none
      none (.next ([-1530000000000, -9000000000000], [3060000000000, 18000000000000]) none none
      (.next ([-3615000000000], [5760000000000]) none none (.next ([-3210000000000, 9000000000000],
      [4740000000000, 0]) none none (.next ([-2145000000000], [2655000000000, 9000000000000]) none
      none (.terminal none none none))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded40_3 : ExcludedOn (model40.B 3 ++ [step40.q]) 9000000000000 (model40.caps 3)
    (model40.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_4 : ExcludedOn (model40.B 4 ++ [step40.q]) 9000000000000 (model40.caps 4)
    (model40.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_5 : ExcludedOn (model40.B 5 ++ [step40.q]) 9000000000000 (model40.caps 5)
    (model40.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_6 : ExcludedOn (model40.B 6 ++ [step40.q]) 9000000000000 (model40.caps 6)
    (model40.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_7 : ExcludedOn (model40.B 7 ++ [step40.q]) 9000000000000 (model40.caps 7)
    (model40.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_8 : ExcludedOn (model40.B 8 ++ [step40.q]) 9000000000000 (model40.caps 8)
    (model40.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_9 : ExcludedOn (model40.B 9 ++ [step40.q]) 9000000000000 (model40.caps 9)
    (model40.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked40 : StepValid model40 9000000000000 step40 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded40_0
    · exact excluded40_1
    · exact (hj rfl).elim
    · exact excluded40_3
    · exact excluded40_4
    · exact excluded40_5
    · exact excluded40_6
    · exact excluded40_7
    · exact excluded40_8
    · exact excluded40_9
theorem next40 : model40.insert step40 = model41 := by
  check_checkpoint_fields

theorem excluded41_0 : ExcludedOn (model41.B 0 ++ [step41.q]) 9000000000000 (model41.caps 0)
    (model41.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_1 : ExcludedOn (model41.B 1 ++ [step41.q]) 9000000000000 (model41.caps 1)
    (model41.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_2 : ExcludedOn (model41.B 2 ++ [step41.q]) 9000000000000 (model41.caps 2)
    (model41.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_3 : ExcludedOn (model41.B 3 ++ [step41.q]) 9000000000000 (model41.caps 3)
    (model41.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_4 : ExcludedOn (model41.B 4 ++ [step41.q]) 9000000000000 (model41.caps 4)
    (model41.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5175000000000], [375000000000]) (some (5, 0, 2))
      (some (5, 1, 2)) (.next ([4590000000000, 0], [630000000000, 9000000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([3315000000000], [960000000000]) (some (5, 1, 2)) (some (5, 1, 2))
      (.next ([3645000000000, -9000000000000], [1905000000000, 9000000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([2340000000000, -9000000000000], [1530000000000, 9000000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1530000000000, 9000000000000], [1530000000000,
      9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([3495000000000], [5550000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([900000000000], [2160000000000, -9000000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1155000000000, 9000000000000], [4020000000000,
      -9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([900000000000], [3690000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([180000000000], [4590000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([0, 0], [1530000000000, 9000000000000]) (some (5, 1, 2)) (some (5, 1,
      2)) (.next ([-375000000000], [5550000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([-630000000000, -9000000000000], [5220000000000, 9000000000000]) (some (5, 1, 2)) (some (5,
      1, 2)) (.next ([-960000000000], [4275000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([-1905000000000, -9000000000000], [5550000000000, 0]) (some (5, 1, 2)) (some (5, 1, 3))
      (.next ([-1530000000000, -9000000000000], [3870000000000]) (some (5, 1, 3)) (some (5, 2, 3))
      (.next ([-1530000000000, -9000000000000], [3060000000000, 18000000000000]) (some (5, 2, 3))
      (some (5, 2, 3)) (.next ([-5550000000000], [9045000000000]) (some (5, 2, 3)) (some (5, 2, 3))
      (.next ([-2160000000000, 9000000000000], [3060000000000, -9000000000000]) (some (5, 2, 3))
      (some (5, 2, 3)) (.next ([-4020000000000, 9000000000000], [5175000000000]) (some (5, 2, 3))
      (some (5, 2, 3)) (.next ([-3690000000000], [4590000000000]) (some (5, 2, 3)) (some (5, 2, 3))
      (.next ([-4590000000000], [4770000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.terminal (some
      (5, 2, 3)) (some (0, 2, 5)) (some (5, 2, 5))))))))))))))))))))))))))) (den := 9000000000000)
      (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded41_5 : ExcludedOn (model41.B 5 ++ [step41.q]) 9000000000000 (model41.caps 5)
    (model41.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_6 : ExcludedOn (model41.B 6 ++ [step41.q]) 9000000000000 (model41.caps 6)
    (model41.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_7 : ExcludedOn (model41.B 7 ++ [step41.q]) 9000000000000 (model41.caps 7)
    (model41.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_9 : ExcludedOn (model41.B 9 ++ [step41.q]) 9000000000000 (model41.caps 9)
    (model41.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked41 : StepValid model41 9000000000000 step41 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded41_0
    · exact excluded41_1
    · exact excluded41_2
    · exact excluded41_3
    · exact excluded41_4
    · exact excluded41_5
    · exact excluded41_6
    · exact excluded41_7
    · exact (hj rfl).elim
    · exact excluded41_9
theorem next41 : model41.insert step41 = model42 := by
  check_checkpoint_fields

theorem excluded42_0 : ExcludedOn (model42.B 0 ++ [step42.q]) 9000000000000 (model42.caps 0)
    (model42.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_1 : ExcludedOn (model42.B 1 ++ [step42.q]) 9000000000000 (model42.caps 1)
    (model42.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_2 : ExcludedOn (model42.B 2 ++ [step42.q]) 9000000000000 (model42.caps 2)
    (model42.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_3 : ExcludedOn (model42.B 3 ++ [step42.q]) 9000000000000 (model42.caps 3)
    (model42.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_4 : ExcludedOn (model42.B 4 ++ [step42.q]) 9000000000000 (model42.caps 4)
    (model42.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_5 : ExcludedOn (model42.B 5 ++ [step42.q]) 9000000000000 (model42.caps 5)
    (model42.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_6 : ExcludedOn (model42.B 6 ++ [step42.q]) 9000000000000 (model42.caps 6)
    (model42.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_7 : ExcludedOn (model42.B 7 ++ [step42.q]) 9000000000000 (model42.caps 7)
    (model42.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_9 : ExcludedOn (model42.B 9 ++ [step42.q]) 9000000000000 (model42.caps 9)
    (model42.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked42 : StepValid model42 9000000000000 step42 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded42_0
    · exact excluded42_1
    · exact excluded42_2
    · exact excluded42_3
    · exact excluded42_4
    · exact excluded42_5
    · exact excluded42_6
    · exact excluded42_7
    · exact (hj rfl).elim
    · exact excluded42_9
theorem next42 : model42.insert step42 = model43 := by
  check_checkpoint_fields

theorem excluded43_0 : ExcludedOn (model43.B 0 ++ [step43.q]) 9000000000000 (model43.caps 0)
    (model43.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_1 : ExcludedOn (model43.B 1 ++ [step43.q]) 9000000000000 (model43.caps 1)
    (model43.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_2 : ExcludedOn (model43.B 2 ++ [step43.q]) 9000000000000 (model43.caps 2)
    (model43.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_3 : ExcludedOn (model43.B 3 ++ [step43.q]) 9000000000000 (model43.caps 3)
    (model43.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([4500000000000], [675000000000]) (some (2, 4, 2))
      (some (3, 4, 2)) (.next ([2754000000000], [621000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([6390000000000], [1530000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([1224000000000, -9000000000000], [621000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([5769000000000], [3375000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([2970000000000, -9000000000000], [2205000000000, 9000000000000]) (some (3, 4, 2)) (some (3,
      4, 2)) (.next ([1125000000000], [3429000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([1215000000000], [4500000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0],
      [1530000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-675000000000],
      [5175000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-621000000000], [3375000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1530000000000, -9000000000000], [7920000000000,
      9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-621000000000], [1845000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3375000000000], [9144000000000])
      (some (0, 1, 2)) (some (4, 1, 2)) (.next ([-2205000000000, -9000000000000], [5175000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-3429000000000], [4554000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([-4500000000000], [5715000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (4, 2, 2)) (some (4, 2, 2))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded43_5 : ExcludedOn (model43.B 5 ++ [step43.q]) 9000000000000 (model43.caps 5)
    (model43.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_6 : ExcludedOn (model43.B 6 ++ [step43.q]) 9000000000000 (model43.caps 6)
    (model43.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_7 : ExcludedOn (model43.B 7 ++ [step43.q]) 9000000000000 (model43.caps 7)
    (model43.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_8 : ExcludedOn (model43.B 8 ++ [step43.q]) 9000000000000 (model43.caps 8)
    (model43.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([4491000000000], [1755000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([3375000000000], [6246000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([1185000000000], [5130000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([69000000000], [3306000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0],
      [5130000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1755000000000], [6246000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6246000000000], [9621000000000]) (some (0, 1, 2))
      (some (0, 3, 2)) (.next ([-5130000000000], [6315000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-3306000000000], [3375000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded43_9 : ExcludedOn (model43.B 9 ++ [step43.q]) 9000000000000 (model43.caps 9)
    (model43.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked43 : StepValid model43 9000000000000 step43 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded43_0
    · exact excluded43_1
    · exact excluded43_2
    · exact excluded43_3
    · exact (hj rfl).elim
    · exact excluded43_5
    · exact excluded43_6
    · exact excluded43_7
    · exact excluded43_8
    · exact excluded43_9
theorem next43 : model43.insert step43 = model44 := by
  check_checkpoint_fields

theorem excluded44_0 : ExcludedOn (model44.B 0 ++ [step44.q]) 9000000000000 (model44.caps 0)
    (model44.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_1 : ExcludedOn (model44.B 1 ++ [step44.q]) 9000000000000 (model44.caps 1)
    (model44.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_2 : ExcludedOn (model44.B 2 ++ [step44.q]) 9000000000000 (model44.caps 2)
    (model44.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_3 : ExcludedOn (model44.B 3 ++ [step44.q]) 9000000000000 (model44.caps 3)
    (model44.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_5 : ExcludedOn (model44.B 5 ++ [step44.q]) 9000000000000 (model44.caps 5)
    (model44.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5835000000000, 0], [1530000000000,
      9000000000000]) (some (5, 0, 3)) (some (5, 1, 3)) (.next ([1710000000000, -9000000000000],
      [885000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([4950000000000], [4125000000000])
      (some (5, 1, 3)) (some (5, 1, 3)) (.next ([1530000000000, 9000000000000], [1530000000000,
      9000000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([2115000000000, 9000000000000],
      [3060000000000, -9000000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([1050000000000],
      [2655000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([1245000000000], [5175000000000])
      (some (5, 1, 3)) (some (5, 1, 4)) (.next ([645000000000, 9000000000000], [4125000000000, 0])
      (some (5, 1, 4)) (some (5, 1, 4)) (.next ([585000000000], [4590000000000]) (some (5, 1, 4))
      (some (5, 1, 4)) (.next ([0, 0], [1530000000000, 9000000000000]) (some (5, 1, 4)) (some (5, 1,
      4)) (.next ([-1530000000000, -9000000000000], [7365000000000, 9000000000000]) (some (5, 1, 4))
      (some (5, 2, 4)) (.next ([-885000000000, 0], [2595000000000, -9000000000000]) (some (5, 2, 4))
      (some (5, 2, 4)) (.next ([-4125000000000], [9075000000000]) (some (5, 2, 4)) (some (5, 3, 4))
      (.next ([-1530000000000, -9000000000000], [3060000000000, 18000000000000]) (some (5, 3, 4))
      (some (5, 3, 4)) (.next ([-3060000000000, 9000000000000], [5175000000000, 0]) (some (5, 3, 4))
      (some (5, 3, 4)) (.next ([-2655000000000], [3705000000000]) (some (5, 3, 4)) (some (5, 3, 4))
      (.next ([-5175000000000], [6420000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next
      ([-4125000000000, 0], [4770000000000, 9000000000000]) (some (5, 3, 4)) (some (5, 3, 5)) (.next
      ([-4590000000000], [5175000000000]) (some (5, 3, 5)) (some (5, 3, 5)) (.terminal (some (5, 3,
      5)) (some (0, 3, 5)) (some (5, 3, 5))))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded44_6 : ExcludedOn (model44.B 6 ++ [step44.q]) 9000000000000 (model44.caps 6)
    (model44.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_7 : ExcludedOn (model44.B 7 ++ [step44.q]) 9000000000000 (model44.caps 7)
    (model44.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_8 : ExcludedOn (model44.B 8 ++ [step44.q]) 9000000000000 (model44.caps 8)
    (model44.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_9 : ExcludedOn (model44.B 9 ++ [step44.q]) 9000000000000 (model44.caps 9)
    (model44.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked44 : StepValid model44 9000000000000 step44 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded44_0
    · exact excluded44_1
    · exact excluded44_2
    · exact excluded44_3
    · exact (hj rfl).elim
    · exact excluded44_5
    · exact excluded44_6
    · exact excluded44_7
    · exact excluded44_8
    · exact excluded44_9
theorem next44 : model44.insert step44 = model45 := by
  check_checkpoint_fields

theorem excluded45_0 : ExcludedOn (model45.B 0 ++ [step45.q]) 9000000000000 (model45.caps 0)
    (model45.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_1 : ExcludedOn (model45.B 1 ++ [step45.q]) 9000000000000 (model45.caps 1)
    (model45.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_2 : ExcludedOn (model45.B 2 ++ [step45.q]) 9000000000000 (model45.caps 2)
    (model45.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_4 : ExcludedOn (model45.B 4 ++ [step45.q]) 9000000000000 (model45.caps 4)
    (model45.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5175000000000], [375000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) fan45Owner4Part0)) (den := 9000000000000)
      (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded45_5 : ExcludedOn (model45.B 5 ++ [step45.q]) 9000000000000 (model45.caps 5)
    (model45.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_6 : ExcludedOn (model45.B 6 ++ [step45.q]) 9000000000000 (model45.caps 6)
    (model45.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_7 : ExcludedOn (model45.B 7 ++ [step45.q]) 9000000000000 (model45.caps 7)
    (model45.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_8 : ExcludedOn (model45.B 8 ++ [step45.q]) 9000000000000 (model45.caps 8)
    (model45.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_9 : ExcludedOn (model45.B 9 ++ [step45.q]) 9000000000000 (model45.caps 9)
    (model45.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked45 : StepValid model45 9000000000000 step45 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded45_0
    · exact excluded45_1
    · exact excluded45_2
    · exact (hj rfl).elim
    · exact excluded45_4
    · exact excluded45_5
    · exact excluded45_6
    · exact excluded45_7
    · exact excluded45_8
    · exact excluded45_9
theorem next45 : model45.insert step45 = model46 := by
  check_checkpoint_fields

theorem excluded46_0 : ExcludedOn (model46.B 0 ++ [step46.q]) 9000000000000 (model46.caps 0)
    (model46.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([7005000000000], [15000000000]) (some (11, 1, 5))
      (some (11, 2, 5)) (.next ([8670000000000], [165000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([6870000000000], [135000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([7005000000000], [240000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([5790000000000],
      [210000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([8250000000000], [330000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([7005000000000], [375000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([5370000000000], [375000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([6885000000000], [705000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([1260000000000], [135000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([4755000000000],
      [585000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6750000000000], [840000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([120000000000], [15000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([4410000000000], [585000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([6630000000000], [1125000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6495000000000], [1260000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5985000000000], [1230000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([5865000000000], [1215000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([7050000000000], [1575000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6915000000000], [1575000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([7425000000000], [1950000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan46Owner0Part3))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded46_1 : ExcludedOn (model46.B 1 ++ [step46.q]) 9000000000000 (model46.caps 1)
    (model46.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_2 : ExcludedOn (model46.B 2 ++ [step46.q]) 9000000000000 (model46.caps 2)
    (model46.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([7875000000000, 0], [510000000000,
      9000000000000]) (some (0, 6, 3)) (some (6, 6, 3)) (.next ([7875000000000, 0], [765000000000,
      9000000000000]) (some (6, 6, 3)) (some (6, 6, 3)) (.next ([7635000000000, 0], [1020000000000,
      9000000000000]) (some (6, 6, 3)) (some (6, 6, 3)) (.next ([7875000000000], [1440000000000])
      (some (6, 6, 3)) (some (6, 6, 3)) (.next ([7470000000000, -9000000000000], [1530000000000,
      9000000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([7635000000000], [1950000000000])
      (some (6, 1, 3)) (some (6, 1, 3)) (.next ([5871000000000, 0], [1530000000000, 9000000000000])
      (some (6, 1, 3)) (some (6, 1, 3)) (.next ([7470000000000, -9000000000000], [2460000000000, 0])
      (some (6, 1, 3)) (some (6, 1, 3)) (.next ([5871000000000], [2460000000000]) (some (6, 1, 3))
      (some (6, 1, 3)) fan46Owner2Part0)))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded46_4 : ExcludedOn (model46.B 4 ++ [step46.q]) 9000000000000 (model46.caps 4)
    (model46.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_5 : ExcludedOn (model46.B 5 ++ [step46.q]) 9000000000000 (model46.caps 5)
    (model46.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_6 : ExcludedOn (model46.B 6 ++ [step46.q]) 9000000000000 (model46.caps 6)
    (model46.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_7 : ExcludedOn (model46.B 7 ++ [step46.q]) 9000000000000 (model46.caps 7)
    (model46.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_8 : ExcludedOn (model46.B 8 ++ [step46.q]) 9000000000000 (model46.caps 8)
    (model46.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_9 : ExcludedOn (model46.B 9 ++ [step46.q]) 9000000000000 (model46.caps 9)
    (model46.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked46 : StepValid model46 9000000000000 step46 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded46_0
    · exact excluded46_1
    · exact excluded46_2
    · exact (hj rfl).elim
    · exact excluded46_4
    · exact excluded46_5
    · exact excluded46_6
    · exact excluded46_7
    · exact excluded46_8
    · exact excluded46_9
theorem next46 : model46.insert step46 = model47 := by
  check_checkpoint_fields

theorem excluded47_0 : ExcludedOn (model47.B 0 ++ [step47.q]) 9000000000000 (model47.caps 0)
    (model47.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([7005000000000], [15000000000]) (some (9, 1, 5))
      (some (9, 2, 5)) (.next ([6870000000000], [135000000000]) (some (9, 2, 5)) (some (9, 2, 5))
      (.next ([7005000000000], [240000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next
      ([5790000000000], [210000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([7005000000000],
      [375000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([5370000000000], [375000000000])
      (some (9, 2, 5)) (some (9, 2, 5)) (.next ([6885000000000], [705000000000]) (some (9, 2, 5))
      (some (9, 2, 5)) (.next ([1260000000000], [135000000000]) (some (9, 2, 5)) (some (9, 2, 5))
      (.next ([6750000000000], [840000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next
      ([120000000000], [15000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([6630000000000],
      [1125000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([6495000000000], [1260000000000])
      (some (9, 2, 5)) (some (9, 2, 5)) (.next ([5985000000000], [1230000000000]) (some (9, 2, 5))
      (some (9, 2, 5)) (.next ([5865000000000], [1215000000000]) (some (9, 2, 5)) (some (9, 2, 5))
      (.next ([5730000000000], [1650000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next
      ([5610000000000], [1635000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([1875000000000],
      [630000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([1530000000000], [630000000000])
      (some (9, 2, 5)) (some (9, 2, 5)) (.next ([525000000000], [375000000000]) (some (9, 2, 5))
      (some (9, 2, 5)) (.next ([510000000000], [375000000000]) (some (9, 2, 5)) (some (9, 2, 5))
      (.next ([4005000000000], [3480000000000]) (some (9, 2, 5)) (some (9, 2, 5))
      fan47Owner0Part3))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded47_1 : ExcludedOn (model47.B 1 ++ [step47.q]) 9000000000000 (model47.caps 1)
    (model47.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_2 : ExcludedOn (model47.B 2 ++ [step47.q]) 9000000000000 (model47.caps 2)
    (model47.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([8235000000000], [360000000000]) (some (0, 6, 3))
      (some (0, 6, 3)) (.next ([7980000000000], [360000000000]) (some (0, 6, 3)) (some (0, 6, 3))
      (.next ([7830000000000, -9000000000000], [405000000000, 9000000000000]) (some (0, 6, 3)) (some
      (0, 6, 3)) (.next ([7875000000000, 0], [510000000000, 9000000000000]) (some (0, 6, 3)) (some
      (0, 6, 3)) (.next ([8595000000000, -9000000000000], [765000000000, 9000000000000]) (some (0,
      6, 3)) (some (0, 6, 3)) (.next ([7875000000000, 0], [765000000000, 9000000000000]) (some (0,
      6, 3)) (some (0, 6, 3)) (.next ([7635000000000, 0], [1020000000000, 9000000000000]) (some (0,
      6, 3)) (some (0, 6, 3)) (.next ([7470000000000, -9000000000000], [1530000000000,
      9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([5871000000000, 0], [1530000000000,
      9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([6996000000000], [2364000000000])
      (some (0, 6, 3)) (some (0, 6, 3)) (.next ([345000000000, -9000000000000], [165000000000,
      9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([360000000000, -9000000000000],
      [405000000000, 9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([510000000000],
      [1254000000000]) (some (0, 6, 3)) (some (0, 6, 3)) fan47Owner2Part0)))))))))))))) (den :=
      9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded47_4 : ExcludedOn (model47.B 4 ++ [step47.q]) 9000000000000 (model47.caps 4)
    (model47.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.witnessedFan (.next ([5175000000000], [375000000000]) (some (3, 0, 5))
      (some (3, 1, 5)) (.next ([7875000000000], [765000000000]) (some (3, 1, 5)) (some (3, 1, 5))
      (.next ([2700000000000], [390000000000]) (some (3, 1, 5)) (some (3, 1, 5)) (.next
      ([6246000000000], [2544000000000]) (some (3, 1, 5)) (some (3, 1, 5)) (.next ([4860000000000],
      [2394000000000]) (some (3, 1, 5)) (some (3, 1, 5)) (.next ([4710000000000], [3930000000000])
      (some (3, 1, 5)) (some (3, 1, 5)) (.next ([2010000000000], [3540000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) (.next ([1530000000000, 9000000000000], [3165000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) (.next ([1155000000000, 9000000000000], [4020000000000, -9000000000000])
      (some (3, 1, 5)) (some (3, 1, 5)) (.next ([621000000000], [4095000000000, -9000000000000])
      (some (3, 1, 5)) (some (3, 1, 5)) (.next ([765000000000, 9000000000000], [7110000000000,
      -9000000000000]) (some (3, 1, 5)) (some (4, 1, 5)) (.next ([0], [3165000000000]) (some (4, 1,
      5)) (some (4, 1, 5)) (.next ([-375000000000], [5550000000000]) (some (0, 1, 5)) (some (0, 1,
      5)) (.next ([-765000000000], [8640000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
      ([-390000000000], [3090000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-2544000000000],
      [8790000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-2394000000000], [7254000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3930000000000], [8640000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-3540000000000], [5550000000000]) (some (0, 1, 3)) (some (0, 5, 3))
      (.next ([-3165000000000], [4695000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-4020000000000, 9000000000000], [5175000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-4095000000000, 9000000000000], [4716000000000, -9000000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-7110000000000, 9000000000000], [7875000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.terminal (some (0, 5, 3)) (some (0, 5, 3)) (some (0, 5,
      3))))))))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  certify_fan

theorem excluded47_5 : ExcludedOn (model47.B 5 ++ [step47.q]) 9000000000000 (model47.caps 5)
    (model47.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_6 : ExcludedOn (model47.B 6 ++ [step47.q]) 9000000000000 (model47.caps 6)
    (model47.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_7 : ExcludedOn (model47.B 7 ++ [step47.q]) 9000000000000 (model47.caps 7)
    (model47.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_8 : ExcludedOn (model47.B 8 ++ [step47.q]) 9000000000000 (model47.caps 8)
    (model47.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_9 : ExcludedOn (model47.B 9 ++ [step47.q]) 9000000000000 (model47.caps 9)
    (model47.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked47 : StepValid model47 9000000000000 step47 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded47_0
    · exact excluded47_1
    · exact excluded47_2
    · exact (hj rfl).elim
    · exact excluded47_4
    · exact excluded47_5
    · exact excluded47_6
    · exact excluded47_7
    · exact excluded47_8
    · exact excluded47_9
theorem next47 : model47.insert step47 = model48 := by
  check_checkpoint_fields

end Aown170000180000
end ConwaySoifer.Simplified.Certificates
