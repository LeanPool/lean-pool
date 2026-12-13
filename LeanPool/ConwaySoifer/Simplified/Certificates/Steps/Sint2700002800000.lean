/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint270000280000

/-!
# Sint 270000 280000 0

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sint270000280000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sint270000280000

theorem excluded0_0 : ExcludedOn (model0.B 0 ++ [step0.q]) 9000000000000 (model0.caps 0) (model0.ord
    0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5209200000000, 2160000000000], [2832600000000,
      -4320000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([5792400000000, 4320000000000],
      [3415800000000, -2160000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([4042800000000,
      -2160000000000], [3415800000000, -2160000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
      ([5209200000000, 2160000000000], [4582200000000, 2160000000000]) (some (6, 1, 3)) (some (6, 1,
      3)) (.next ([583200000000, 2160000000000], [583200000000, 2160000000000]) (some (6, 1, 3))
      (some (6, 1, 3)) (.next ([4042800000000, -2160000000000], [5165400000000, 4320000000000])
      (some (6, 1, 3)) (some (6, 2, 4)) (.next ([3459600000000, -4320000000000], [4582200000000,
      2160000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([0, 0], [1749600000000,
      6480000000000]) (some (6, 2, 4)) (some (6, 2, 6)) (.next ([-2832600000000, 4320000000000],
      [8041800000000, -2160000000000]) (some (6, 2, 6)) (some (6, 2, 6)) (.next ([-3415800000000,
      2160000000000], [9208200000000, 2160000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next
      ([-3415800000000, 2160000000000], [7458600000000, -4320000000000]) (some (0, 2, 6)) (some (0,
      2, 6)) (.next ([-4582200000000, -2160000000000], [9791400000000, 4320000000000]) (some (0, 2,
      6)) (some (0, 2, 6)) (.next ([-583200000000, -2160000000000], [1166400000000, 4320000000000])
      (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-5165400000000, -4320000000000], [9208200000000,
      2160000000000]) (some (0, 2, 6)) (some (1, 3, 6)) (.next ([-4582200000000, -2160000000000],
      [8041800000000, -2160000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.terminal (some (1, 3, 6))
      (some (1, 3, 6)) (some (1, 3, 6))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded0_1 : ExcludedOn (model0.B 1 ++ [step0.q]) 9000000000000 (model0.caps 1) (model0.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_2 : ExcludedOn (model0.B 2 ++ [step0.q]) 9000000000000 (model0.caps 2) (model0.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_4 : ExcludedOn (model0.B 4 ++ [step0.q]) 9000000000000 (model0.caps 4) (model0.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_5 : ExcludedOn (model0.B 5 ++ [step0.q]) 9000000000000 (model0.caps 5) (model0.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_6 : ExcludedOn (model0.B 6 ++ [step0.q]) 9000000000000 (model0.caps 6) (model0.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_7 : ExcludedOn (model0.B 7 ++ [step0.q]) 9000000000000 (model0.caps 7) (model0.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_8 : ExcludedOn (model0.B 8 ++ [step0.q]) 9000000000000 (model0.caps 8) (model0.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_9 : ExcludedOn (model0.B 9 ++ [step0.q]) 9000000000000 (model0.caps 9) (model0.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked0 : StepValid model0 9000000000000 step0 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded0_0
    · exact excluded0_1
    · exact excluded0_2
    · exact (hj rfl).elim
    · exact excluded0_4
    · exact excluded0_5
    · exact excluded0_6
    · exact excluded0_7
    · exact excluded0_8
    · exact excluded0_9
theorem next0 : model0.insert step0 = model1 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded1_0 : ExcludedOn (model1.B 0 ++ [step1.q]) 9000000000000 (model1.caps 0) (model1.ord
    0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5773200000000, 2160000000000], [2643600000000,
      -4320000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([6356400000000, 4320000000000],
      [3226800000000, -2160000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([4606800000000,
      -2160000000000], [3226800000000, -2160000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
      ([5773200000000, 2160000000000], [4393200000000, 2160000000000]) (some (6, 1, 3)) (some (6, 1,
      3)) (.next ([583200000000, 2160000000000], [583200000000, 2160000000000]) (some (6, 1, 3))
      (some (6, 1, 3)) (.next ([4606800000000, -2160000000000], [4976400000000, 4320000000000])
      (some (6, 1, 3)) (some (6, 2, 4)) (.next ([4023600000000, -4320000000000], [4393200000000,
      2160000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([0, 0], [1749600000000,
      6480000000000]) (some (6, 2, 4)) (some (6, 2, 6)) (.next ([-2643600000000, 4320000000000],
      [8416800000000, -2160000000000]) (some (6, 2, 6)) (some (6, 2, 6)) (.next ([-3226800000000,
      2160000000000], [9583200000000, 2160000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next
      ([-3226800000000, 2160000000000], [7833600000000, -4320000000000]) (some (0, 2, 6)) (some (0,
      2, 6)) (.next ([-4393200000000, -2160000000000], [10166400000000, 4320000000000]) (some (0, 2,
      6)) (some (0, 2, 6)) (.next ([-583200000000, -2160000000000], [1166400000000, 4320000000000])
      (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-4976400000000, -4320000000000], [9583200000000,
      2160000000000]) (some (0, 2, 6)) (some (1, 3, 6)) (.next ([-4393200000000, -2160000000000],
      [8416800000000, -2160000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.terminal (some (1, 3, 6))
      (some (1, 3, 6)) (some (1, 3, 6))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded1_1 : ExcludedOn (model1.B 1 ++ [step1.q]) 9000000000000 (model1.caps 1) (model1.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_2 : ExcludedOn (model1.B 2 ++ [step1.q]) 9000000000000 (model1.caps 2) (model1.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_4 : ExcludedOn (model1.B 4 ++ [step1.q]) 9000000000000 (model1.caps 4) (model1.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_5 : ExcludedOn (model1.B 5 ++ [step1.q]) 9000000000000 (model1.caps 5) (model1.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_6 : ExcludedOn (model1.B 6 ++ [step1.q]) 9000000000000 (model1.caps 6) (model1.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_7 : ExcludedOn (model1.B 7 ++ [step1.q]) 9000000000000 (model1.caps 7) (model1.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_8 : ExcludedOn (model1.B 8 ++ [step1.q]) 9000000000000 (model1.caps 8) (model1.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_9 : ExcludedOn (model1.B 9 ++ [step1.q]) 9000000000000 (model1.caps 9) (model1.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked1 : StepValid model1 9000000000000 step1 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded1_0
    · exact excluded1_1
    · exact excluded1_2
    · exact (hj rfl).elim
    · exact excluded1_4
    · exact excluded1_5
    · exact excluded1_6
    · exact excluded1_7
    · exact excluded1_8
    · exact excluded1_9
theorem next1 : model1.insert step1 = model2 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded2_1 : ExcludedOn (model2.B 1 ++ [step2.q]) 9000000000000 (model2.caps 1) (model2.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_2 : ExcludedOn (model2.B 2 ++ [step2.q]) 9000000000000 (model2.caps 2) (model2.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_3 : ExcludedOn (model2.B 3 ++ [step2.q]) 9000000000000 (model2.caps 3) (model2.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6105000000000, -9000000000000], [1680000000000,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([5001000000000], [2055000000000,
      9000000000000]) (some (3, 0, 4)) (some (3, 4, 4)) (.next ([5940000000000], [2595000000000])
      (some (3, 4, 4)) (some (3, 4, 4)) (.next ([5190000000000], [2430000000000, 9000000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([5376000000000], [2784000000000]) (some (3, 4, 2))
      (some (3, 4, 2)) (.next ([189000000000], [375000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([750000000000], [7785000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([375000000000], [4626000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0],
      [2430000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-1680000000000,
      -9000000000000], [7785000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2055000000000,
      -9000000000000], [7056000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-2595000000000], [8535000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2430000000000,
      -9000000000000], [7620000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-2784000000000], [8160000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000],
      [564000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-7785000000000], [8535000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4626000000000], [5001000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2))))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded2_4 : ExcludedOn (model2.B 4 ++ [step2.q]) 9000000000000 (model2.caps 4) (model2.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7785000000000], [465000000000]) (some (2, 0, 3))
      (some (2, 1, 3)) (.next ([5355000000000, -9000000000000], [2895000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2430000000000, 9000000000000], [2430000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1965000000000, 9000000000000],
      [5820000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-465000000000],
      [8250000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2895000000000, -9000000000000],
      [8250000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2430000000000,
      -9000000000000], [4860000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([-5820000000000, 9000000000000], [7785000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded2_5 : ExcludedOn (model2.B 5 ++ [step2.q]) 9000000000000 (model2.caps 5) (model2.ord
    5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8250000000000], [1215000000000]) (some (3, 0,
      2)) (some (3, 1, 2)) (.next ([5820000000000, -9000000000000], [3645000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2430000000000, 9000000000000], [2430000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([1215000000000, 9000000000000],
      [7035000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1215000000000],
      [9465000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3645000000000, -9000000000000],
      [9465000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2430000000000, -9000000000000],
      [4860000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-7035000000000,
      9000000000000], [8250000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded2_6 : ExcludedOn (model2.B 6 ++ [step2.q]) 9000000000000 (model2.caps 6) (model2.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_7 : ExcludedOn (model2.B 7 ++ [step2.q]) 9000000000000 (model2.caps 7) (model2.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_8 : ExcludedOn (model2.B 8 ++ [step2.q]) 9000000000000 (model2.caps 8) (model2.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_9 : ExcludedOn (model2.B 9 ++ [step2.q]) 9000000000000 (model2.caps 9) (model2.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked2 : StepValid model2 9000000000000 step2 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded2_1
    · exact excluded2_2
    · exact excluded2_3
    · exact excluded2_4
    · exact excluded2_5
    · exact excluded2_6
    · exact excluded2_7
    · exact excluded2_8
    · exact excluded2_9
theorem next2 : model2.insert step2 = model3 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded3_1 : ExcludedOn (model3.B 1 ++ [step3.q]) 9000000000000 (model3.caps 1) (model3.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_2 : ExcludedOn (model3.B 2 ++ [step3.q]) 9000000000000 (model3.caps 2) (model3.ord
    2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7035000000000, -9000000000000], [1215000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([7785000000000, -9000000000000],
      [1680000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([6570000000000,
      -9000000000000], [2430000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([1215000000000], [8250000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-1215000000000,
      -9000000000000], [8250000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([-1680000000000,
      -9000000000000], [9465000000000, 0]) (some (0, 3, 2)) (some (3, 3, 2)) (.next
      ([-2430000000000, -9000000000000], [9000000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([-8250000000000], [9465000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some
      (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded3_3 : ExcludedOn (model3.B 3 ++ [step3.q]) 9000000000000 (model3.caps 3) (model3.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5820000000000, -9000000000000], [1965000000000,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([5001000000000], [2055000000000,
      9000000000000]) (some (3, 0, 4)) (some (3, 4, 4)) (.next ([5655000000000], [2595000000000])
      (some (3, 4, 4)) (some (3, 4, 4)) (.next ([5190000000000], [2430000000000, 9000000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([5091000000000], [2784000000000]) (some (3, 4, 2))
      (some (3, 4, 2)) (.next ([189000000000], [375000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([375000000000], [4626000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([465000000000], [7785000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0],
      [2430000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-1965000000000,
      -9000000000000], [7785000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2055000000000,
      -9000000000000], [7056000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-2595000000000], [8250000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2430000000000,
      -9000000000000], [7620000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-2784000000000], [7875000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000],
      [564000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4626000000000], [5001000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-7785000000000], [8250000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2))))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded3_4 : ExcludedOn (model3.B 4 ++ [step3.q]) 9000000000000 (model3.caps 4) (model3.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7785000000000], [750000000000]) (some (2, 0, 3))
      (some (2, 1, 3)) (.next ([5355000000000, -9000000000000], [3180000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2430000000000, 9000000000000], [2430000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1680000000000, 9000000000000],
      [6105000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-750000000000],
      [8535000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3180000000000, -9000000000000],
      [8535000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2430000000000,
      -9000000000000], [4860000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([-6105000000000, 9000000000000], [7785000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded3_5 : ExcludedOn (model3.B 5 ++ [step3.q]) 9000000000000 (model3.caps 5) (model3.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_6 : ExcludedOn (model3.B 6 ++ [step3.q]) 9000000000000 (model3.caps 6) (model3.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_7 : ExcludedOn (model3.B 7 ++ [step3.q]) 9000000000000 (model3.caps 7) (model3.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_8 : ExcludedOn (model3.B 8 ++ [step3.q]) 9000000000000 (model3.caps 8) (model3.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_9 : ExcludedOn (model3.B 9 ++ [step3.q]) 9000000000000 (model3.caps 9) (model3.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked3 : StepValid model3 9000000000000 step3 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded3_1
    · exact excluded3_2
    · exact excluded3_3
    · exact excluded3_4
    · exact excluded3_5
    · exact excluded3_6
    · exact excluded3_7
    · exact excluded3_8
    · exact excluded3_9
theorem next3 : model3.insert step3 = model4 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded4_1 : ExcludedOn (model4.B 1 ++ [step4.q]) 9000000000000 (model4.caps 1) (model4.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_2 : ExcludedOn (model4.B 2 ++ [step4.q]) 9000000000000 (model4.caps 2) (model4.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_3 : ExcludedOn (model4.B 3 ++ [step4.q]) 9000000000000 (model4.caps 3) (model4.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6570000000000, -9000000000000], [1425000000000,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([5001000000000], [2055000000000,
      9000000000000]) (some (3, 0, 4)) (some (3, 4, 4)) (.next ([6195000000000], [2805000000000])
      (some (3, 4, 4)) (some (3, 4, 4)) (.next ([5190000000000], [2430000000000, 9000000000000])
      (some (3, 4, 2)) (some (3, 4, 2)) (.next ([5631000000000], [2994000000000]) (some (3, 4, 2))
      (some (3, 4, 2)) (.next ([189000000000], [375000000000]) (some (3, 4, 2)) (some (3, 4, 2))
      (.next ([1005000000000], [7995000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([375000000000], [4626000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0],
      [2430000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-1425000000000,
      -9000000000000], [7995000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2055000000000,
      -9000000000000], [7056000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-2805000000000], [9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2430000000000,
      -9000000000000], [7620000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-2994000000000], [8625000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000],
      [564000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-7995000000000], [9000000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4626000000000], [5001000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2))))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded4_4 : ExcludedOn (model4.B 4 ++ [step4.q]) 9000000000000 (model4.caps 4) (model4.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5565000000000, -9000000000000], [2430000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([2430000000000, 9000000000000],
      [2430000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2430000000000,
      9000000000000], [5565000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0,
      0], [2430000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-2430000000000,
      -9000000000000], [7995000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2430000000000, -9000000000000], [4860000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-5565000000000, 9000000000000], [7995000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded4_5 : ExcludedOn (model4.B 5 ++ [step4.q]) 9000000000000 (model4.caps 5) (model4.ord
    5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7995000000000], [1005000000000]) (some (3, 0,
      2)) (some (3, 1, 2)) (.next ([5565000000000, -9000000000000], [3435000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2430000000000, 9000000000000], [2430000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([1425000000000, 9000000000000],
      [6570000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1005000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3435000000000, -9000000000000],
      [9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2430000000000, -9000000000000],
      [4860000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-6570000000000,
      9000000000000], [7995000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded4_6 : ExcludedOn (model4.B 6 ++ [step4.q]) 9000000000000 (model4.caps 6) (model4.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_7 : ExcludedOn (model4.B 7 ++ [step4.q]) 9000000000000 (model4.caps 7) (model4.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_8 : ExcludedOn (model4.B 8 ++ [step4.q]) 9000000000000 (model4.caps 8) (model4.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_9 : ExcludedOn (model4.B 9 ++ [step4.q]) 9000000000000 (model4.caps 9) (model4.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked4 : StepValid model4 9000000000000 step4 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded4_1
    · exact excluded4_2
    · exact excluded4_3
    · exact excluded4_4
    · exact excluded4_5
    · exact excluded4_6
    · exact excluded4_7
    · exact excluded4_8
    · exact excluded4_9
theorem next4 : model4.insert step4 = model5 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded5_1 : ExcludedOn (model5.B 1 ++ [step5.q]) 9000000000000 (model5.caps 1) (model5.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7785000000000, 9000000000000], [945000000000,
      -9000000000000]) none none (.next ([5355000000000], [3375000000000]) none none (.next
      ([2430000000000, 9000000000000], [2430000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([2925000000000, -9000000000000], [3375000000000, 0]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([0, 0], [2430000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-945000000000, 9000000000000], [8730000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next
      ([-3375000000000], [8730000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-2430000000000,
      -9000000000000], [4860000000000, 18000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next
      ([-3375000000000, 0], [6300000000000, -9000000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.terminal (some (3, 1, 0)) none none))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded5_2 : ExcludedOn (model5.B 2 ++ [step5.q]) 9000000000000 (model5.caps 2) (model5.ord
    2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3375000000000], [270000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([6570000000000, -9000000000000], [2430000000000, 9000000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2925000000000, -9000000000000], [3375000000000, 0])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([945000000000, -9000000000000], [2700000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0], [2430000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([-270000000000], [3645000000000])
      (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-2430000000000, -9000000000000], [9000000000000,
      0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3375000000000, 0], [6300000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2700000000000, -9000000000000],
      [3645000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded5_3 : ExcludedOn (model5.B 3 ++ [step5.q]) 9000000000000 (model5.caps 3) (model5.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3645000000000], [435000000000]) (some (2, 0, 4))
      (some (3, 0, 4)) (.next ([3270000000000], [999000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([5001000000000], [2055000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([5190000000000], [2430000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([3645000000000], [5625000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([189000000000], [375000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([1215000000000,
      -9000000000000], [8055000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([375000000000], [4626000000000]) (some (3, 0, 4)) (some (3, 4, 4)) (.next ([0],
      [2430000000000, 9000000000000]) (some (3, 4, 4)) (some (3, 4, 4)) (.next ([-435000000000],
      [4080000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-999000000000], [4269000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2055000000000, -9000000000000], [7056000000000,
      9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2430000000000, -9000000000000],
      [7620000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5625000000000],
      [9270000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [564000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-8055000000000, -9000000000000], [9270000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4626000000000], [5001000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2))))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded5_4 : ExcludedOn (model5.B 4 ++ [step5.q]) 9000000000000 (model5.caps 4) (model5.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded5_5 : ExcludedOn (model5.B 5 ++ [step5.q]) 9000000000000 (model5.caps 5) (model5.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded5_6 : ExcludedOn (model5.B 6 ++ [step5.q]) 9000000000000 (model5.caps 6) (model5.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded5_7 : ExcludedOn (model5.B 7 ++ [step5.q]) 9000000000000 (model5.caps 7) (model5.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded5_8 : ExcludedOn (model5.B 8 ++ [step5.q]) 9000000000000 (model5.caps 8) (model5.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded5_9 : ExcludedOn (model5.B 9 ++ [step5.q]) 9000000000000 (model5.caps 9) (model5.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked5 : StepValid model5 9000000000000 step5 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded5_1
    · exact excluded5_2
    · exact excluded5_3
    · exact excluded5_4
    · exact excluded5_5
    · exact excluded5_6
    · exact excluded5_7
    · exact excluded5_8
    · exact excluded5_9
theorem next5 : model5.insert step5 = model6 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded6_1 : ExcludedOn (model6.B 1 ++ [step6.q]) 9000000000000 (model6.caps 1) (model6.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_2 : ExcludedOn (model6.B 2 ++ [step6.q]) 9000000000000 (model6.caps 2) (model6.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_3 : ExcludedOn (model6.B 3 ++ [step6.q]) 9000000000000 (model6.caps 3) (model6.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_4 : ExcludedOn (model6.B 4 ++ [step6.q]) 9000000000000 (model6.caps 4) (model6.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6945000000000, -9000000000000], [1245000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([2430000000000, 9000000000000],
      [2430000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([3615000000000,
      9000000000000], [5760000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next
      ([1185000000000], [8190000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-1245000000000,
      -9000000000000], [8190000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2430000000000, -9000000000000], [4860000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-5760000000000, 9000000000000], [9375000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.next ([-8190000000000], [9375000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal
      (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded6_5 : ExcludedOn (model6.B 5 ++ [step6.q]) 9000000000000 (model6.caps 5) (model6.ord
    5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5760000000000, -9000000000000], [2055000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([2430000000000, 9000000000000],
      [2430000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2805000000000,
      9000000000000], [5385000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next
      ([375000000000], [7815000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2055000000000,
      -9000000000000], [7815000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-2430000000000,
      -9000000000000], [4860000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-5385000000000, 9000000000000], [8190000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-7815000000000], [8190000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded6_6 : ExcludedOn (model6.B 6 ++ [step6.q]) 9000000000000 (model6.caps 6) (model6.ord
    6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7815000000000], [810000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([5385000000000, -9000000000000], [3240000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2430000000000, 9000000000000], [2430000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1620000000000, 9000000000000],
      [6195000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [2430000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-810000000000],
      [8625000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-3240000000000, -9000000000000],
      [8625000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2430000000000, -9000000000000],
      [4860000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-6195000000000,
      9000000000000], [7815000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded6_7 : ExcludedOn (model6.B 7 ++ [step6.q]) 9000000000000 (model6.caps 7) (model6.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_8 : ExcludedOn (model6.B 8 ++ [step6.q]) 9000000000000 (model6.caps 8) (model6.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_9 : ExcludedOn (model6.B 9 ++ [step6.q]) 9000000000000 (model6.caps 9) (model6.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked6 : StepValid model6 9000000000000 step6 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded6_1
    · exact excluded6_2
    · exact excluded6_3
    · exact excluded6_4
    · exact excluded6_5
    · exact excluded6_6
    · exact excluded6_7
    · exact excluded6_8
    · exact excluded6_9
theorem next6 : model6.insert step6 = model7 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded7_1 : ExcludedOn (model7.B 1 ++ [step7.q]) 9000000000000 (model7.caps 1) (model7.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7815000000000, 9000000000000], [810000000000,
      -9000000000000]) none none (.next ([5385000000000], [3240000000000]) none none (.next
      ([2430000000000, 9000000000000], [2430000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([2955000000000, -9000000000000], [3240000000000, 0]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([0, 0], [2430000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-810000000000, 9000000000000], [8625000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next
      ([-3240000000000], [8625000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-2430000000000,
      -9000000000000], [4860000000000, 18000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next
      ([-3240000000000, 0], [6195000000000, -9000000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.terminal (some (3, 1, 0)) none none))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded7_2 : ExcludedOn (model7.B 2 ++ [step7.q]) 9000000000000 (model7.caps 2) (model7.ord
    2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3240000000000], [375000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([6570000000000, -9000000000000], [2430000000000, 9000000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2955000000000, -9000000000000], [3240000000000, 0])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([810000000000, -9000000000000], [2805000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([0, 0], [2430000000000,
      9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([-375000000000], [3615000000000])
      (some (0, 1, 1)) (some (0, 1, 2)) (.next ([-2430000000000, -9000000000000], [9000000000000,
      0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3240000000000, 0], [6195000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2805000000000, -9000000000000],
      [3615000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (3, 1,
      0)) (some (3, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded7_3 : ExcludedOn (model7.B 3 ++ [step7.q]) 9000000000000 (model7.caps 3) (model7.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3615000000000], [570000000000]) (some (2, 0, 4))
      (some (3, 0, 4)) (.next ([3240000000000], [1134000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([5001000000000], [2055000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([5190000000000], [2430000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([3615000000000], [5760000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([189000000000], [375000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([1185000000000,
      -9000000000000], [8190000000000, 9000000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([375000000000], [4626000000000]) (some (3, 0, 4)) (some (3, 4, 4)) (.next ([0],
      [2430000000000, 9000000000000]) (some (3, 4, 4)) (some (3, 4, 4)) (.next ([-570000000000],
      [4185000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-1134000000000], [4374000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2055000000000, -9000000000000], [7056000000000,
      9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2430000000000, -9000000000000],
      [7620000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5760000000000],
      [9375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [564000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-8190000000000, -9000000000000], [9375000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4626000000000], [5001000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2))))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded7_4 : ExcludedOn (model7.B 4 ++ [step7.q]) 9000000000000 (model7.caps 4) (model7.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded7_5 : ExcludedOn (model7.B 5 ++ [step7.q]) 9000000000000 (model7.caps 5) (model7.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded7_6 : ExcludedOn (model7.B 6 ++ [step7.q]) 9000000000000 (model7.caps 6) (model7.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded7_7 : ExcludedOn (model7.B 7 ++ [step7.q]) 9000000000000 (model7.caps 7) (model7.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded7_8 : ExcludedOn (model7.B 8 ++ [step7.q]) 9000000000000 (model7.caps 8) (model7.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded7_9 : ExcludedOn (model7.B 9 ++ [step7.q]) 9000000000000 (model7.caps 9) (model7.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked7 : StepValid model7 9000000000000 step7 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded7_1
    · exact excluded7_2
    · exact excluded7_3
    · exact excluded7_4
    · exact excluded7_5
    · exact excluded7_6
    · exact excluded7_7
    · exact excluded7_8
    · exact excluded7_9
theorem next7 : model7.insert step7 = model8 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

end Sint270000280000
end ConwaySoifer.Simplified.Certificates
