/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown330000340000

/-!
# Aown 330000 340000 0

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown330000340000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown330000340000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan6Owner0Part0 : FanWitness := (.next ([-81600000000, 1980000000000], [2138400000000,
    1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-96600000000, 1980000000000],
    [2138400000000, 1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-375000000000],
    [1860000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-1663200000000, 3960000000000],
    [7941600000000, -1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-1845000000000],
    [8595000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-2235000000000], [9345000000000])
    (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-471600000000, 1980000000000], [1778400000000,
    1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-653400000000, -1980000000000],
    [2431800000000, 3960000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-181800000000,
    -3960000000000], [653400000000, 1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([-3705000000000], [10080000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-571800000000,
    -3960000000000], [1403400000000, 1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([-3623400000000, -1980000000000], [7941600000000, -1980000000000]) (some (0, 3, 8)) (some (0,
    3, 8)) (.next ([-4276800000000, -3960000000000], [9248400000000, 1980000000000]) (some (0, 3,
    8)) (some (0, 3, 8)) (.next ([-360000000000], [735000000000]) (some (0, 3, 8)) (some (0, 8, 8))
    (.next ([-1388400000000, -1980000000000], [2791800000000, 3960000000000]) (some (0, 8, 8)) (some
    (1, 8, 8)) (.next ([-735000000000], [1470000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.next
    ([-1403400000000, -1980000000000], [2791800000000, 3960000000000]) (some (1, 8, 8)) (some (1, 8,
    8)) (.next ([-375000000000], [735000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.next
    ([-390000000000], [750000000000]) (some (1, 8, 8)) (some (2, 8, 8)) (.next ([-831600000000,
    1980000000000], [1403400000000, 1980000000000]) (some (2, 8, 8)) (some (2, 8, 8)) (.next
    ([-1778400000000, -1980000000000], [2431800000000, 3960000000000]) (some (2, 8, 8)) (some (2, 8,
    8)) (.next ([-1306800000000, -3960000000000], [1778400000000, 1980000000000]) (some (2, 8, 8))
    (some (2, 8, 8)) (.next ([-2041800000000, -3960000000000], [2138400000000, 1980000000000]) (some
    (2, 8, 8)) (some (2, 8, 8)) (.next ([-2056800000000, -3960000000000], [2138400000000,
    1980000000000]) (some (2, 8, 8)) (some (2, 8, 8)) (.terminal (some (2, 8, 8)) (some (2, 8, 8))
    (some (2, 8, 8)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan6Owner0Part1 : FanWitness := (.next ([2041800000000, 3960000000000], [96600000000,
    -1980000000000]) (some (8, 2, 8)) (some (8, 2, 8)) (.next ([1485000000000], [375000000000])
    (some (8, 2, 8)) (some (8, 2, 8)) (.next ([6278400000000, 1980000000000], [1663200000000,
    -3960000000000]) (some (8, 2, 8)) (some (8, 2, 8)) (.next ([6750000000000], [1845000000000])
    (some (6, 2, 8)) (some (6, 2, 8)) (.next ([7110000000000], [2235000000000]) (some (6, 2, 8))
    (some (6, 2, 8)) (.next ([1306800000000, 3960000000000], [471600000000, -1980000000000]) (some
    (6, 2, 8)) (some (6, 2, 8)) (.next ([1778400000000, 1980000000000], [653400000000,
    1980000000000]) (some (6, 2, 8)) (some (6, 2, 8)) (.next ([471600000000, -1980000000000],
    [181800000000, 3960000000000]) (some (6, 2, 8)) (some (6, 2, 8)) (.next ([6375000000000],
    [3705000000000]) (some (6, 2, 8)) (some (7, 2, 8)) (.next ([831600000000, -1980000000000],
    [571800000000, 3960000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([4318200000000,
    -3960000000000], [3623400000000, 1980000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([4971600000000, -1980000000000], [4276800000000, 3960000000000]) (some (7, 2, 8)) (some (7, 2,
    8)) (.next ([375000000000], [360000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([1403400000000, 1980000000000], [1388400000000, 1980000000000]) (some (7, 2, 8)) (some (7, 2,
    8)) (.next ([735000000000], [735000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([1388400000000, 1980000000000], [1403400000000, 1980000000000]) (some (7, 2, 8)) (some (7, 2,
    8)) (.next ([360000000000], [375000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([360000000000], [390000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([571800000000,
    3960000000000], [831600000000, -1980000000000]) (some (0, 2, 8)) (some (0, 2, 8)) (.next
    ([653400000000, 1980000000000], [1778400000000, 1980000000000]) (some (0, 2, 8)) (some (0, 3,
    8)) (.next ([471600000000, -1980000000000], [1306800000000, 3960000000000]) (some (0, 3, 8))
    (some (0, 3, 8)) (.next ([96600000000, -1980000000000], [2041800000000, 3960000000000]) (some
    (0, 3, 8)) (some (0, 3, 8)) (.next ([81600000000, -1980000000000], [2056800000000,
    3960000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([0], [1125000000000]) (some (0, 3, 8))
    (some (0, 3, 8)) fan6Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan7Owner0Part0 : FanWitness := (.next ([-81600000000, 1980000000000], [2138400000000,
    1980000000000]) (some (0, 8, 8)) (some (0, 8, 8)) (.next ([-96600000000, 1980000000000],
    [2138400000000, 1980000000000]) (some (0, 8, 8)) (some (0, 8, 8)) (.next ([-375000000000],
    [1860000000000]) (some (0, 8, 8)) (some (0, 8, 8)) (.next ([-471600000000, 1980000000000],
    [1778400000000, 1980000000000]) (some (0, 8, 8)) (some (0, 8, 8)) (.next ([-653400000000,
    -1980000000000], [2431800000000, 3960000000000]) (some (0, 8, 8)) (some (0, 8, 8)) (.next
    ([-181800000000, -3960000000000], [653400000000, 1980000000000]) (some (0, 8, 8)) (some (0, 8,
    8)) (.next ([-571800000000, -3960000000000], [1403400000000, 1980000000000]) (some (0, 8, 8))
    (some (0, 8, 8)) (.next ([-360000000000], [735000000000]) (some (0, 8, 8)) (some (0, 8, 8))
    (.next ([-1388400000000, -1980000000000], [2791800000000, 3960000000000]) (some (0, 8, 8)) (some
    (1, 8, 8)) (.next ([-735000000000], [1470000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.next
    ([-1403400000000, -1980000000000], [2791800000000, 3960000000000]) (some (1, 8, 8)) (some (1, 8,
    8)) (.next ([-4039200000000, 3960000000000], [7971600000000, -1980000000000]) (some (1, 8, 8))
    (some (1, 8, 6)) (.next ([-375000000000], [735000000000]) (some (1, 8, 6)) (some (1, 8, 6))
    (.next ([-390000000000], [750000000000]) (some (1, 8, 6)) (some (2, 8, 6)) (.next
    ([-5346000000000], [9750000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next ([-831600000000,
    1980000000000], [1403400000000, 1980000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next
    ([-6096000000000], [10110000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next ([-4692600000000,
    1980000000000], [7318200000000, -3960000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next
    ([-6471000000000], [9750000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next ([-6831000000000],
    [9375000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next ([-1306800000000, -3960000000000],
    [1778400000000, 1980000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next ([-5999400000000,
    -1980000000000], [7971600000000, -1980000000000]) (some (2, 8, 6)) (some (2, 8, 6)) (.next
    ([-2041800000000, -3960000000000], [2138400000000, 1980000000000]) (some (2, 8, 6)) (some (2, 8,
    6)) (.next ([-2056800000000, -3960000000000], [2138400000000, 1980000000000]) (some (2, 8, 6))
    (some (2, 8, 6)) (.terminal (some (2, 8, 6)) (some (2, 8, 6)) (some (2, 8,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan7Owner0Part1 : FanWitness := (.next ([2041800000000, 3960000000000], [96600000000,
    -1980000000000]) (some (6, 2, 8)) (some (6, 2, 8)) (.next ([1485000000000], [375000000000])
    (some (6, 2, 8)) (some (6, 2, 8)) (.next ([1306800000000, 3960000000000], [471600000000,
    -1980000000000]) (some (6, 2, 8)) (some (6, 2, 8)) (.next ([1778400000000, 1980000000000],
    [653400000000, 1980000000000]) (some (6, 2, 8)) (some (6, 2, 8)) (.next ([471600000000,
    -1980000000000], [181800000000, 3960000000000]) (some (6, 2, 8)) (some (6, 2, 8)) (.next
    ([831600000000, -1980000000000], [571800000000, 3960000000000]) (some (6, 2, 8)) (some (7, 2,
    8)) (.next ([375000000000], [360000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([1403400000000, 1980000000000], [1388400000000, 1980000000000]) (some (7, 2, 8)) (some (7, 2,
    8)) (.next ([735000000000], [735000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([1388400000000, 1980000000000], [1403400000000, 1980000000000]) (some (7, 2, 8)) (some (7, 2,
    8)) (.next ([3932400000000, 1980000000000], [4039200000000, -3960000000000]) (some (7, 2, 8))
    (some (7, 2, 8)) (.next ([360000000000], [375000000000]) (some (7, 2, 8)) (some (7, 2, 8))
    (.next ([360000000000], [390000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([4404000000000], [5346000000000]) (some (0, 2, 8)) (some (0, 2, 8)) (.next ([571800000000,
    3960000000000], [831600000000, -1980000000000]) (some (0, 2, 8)) (some (0, 2, 8)) (.next
    ([4014000000000], [6096000000000]) (some (0, 2, 8)) (some (0, 3, 8)) (.next ([2625600000000,
    -1980000000000], [4692600000000, -1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([3279000000000], [6471000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([2544000000000],
    [6831000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([471600000000, -1980000000000],
    [1306800000000, 3960000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([1972200000000,
    -3960000000000], [5999400000000, 1980000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([96600000000, -1980000000000], [2041800000000, 3960000000000]) (some (0, 3, 8)) (some (0, 8,
    8)) (.next ([81600000000, -1980000000000], [2056800000000, 3960000000000]) (some (0, 8, 8))
    (some (0, 8, 8)) (.next ([0], [1125000000000]) (some (0, 8, 8)) (some (0, 8, 8))
    fan7Owner0Part0))))))))))))))))))))))))

theorem excluded0_1 : ExcludedOn (model0.B 1 ++ [step0.q]) 9000000000000 (model0.caps 1) (model0.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_2 : ExcludedOn (model0.B 2 ++ [step0.q]) 9000000000000 (model0.caps 2) (model0.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_3 : ExcludedOn (model0.B 3 ++ [step0.q]) 9000000000000 (model0.caps 3) (model0.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5295000000000, -9000000000000], [2220000000000,
      9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([2970000000000, 9000000000000],
      [2970000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([3720000000000,
      9000000000000], [4545000000000, -9000000000000]) (some (2, 3, 3)) (some (2, 3, 3)) (.next
      ([750000000000], [7515000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([0],
      [2970000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([-2220000000000,
      -9000000000000], [7515000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-2970000000000,
      -9000000000000], [5940000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-4545000000000, 9000000000000], [8265000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-7515000000000], [8265000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3,
      1)) (some (0, 3, 1)) (some (0, 3, 1))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded0_4 : ExcludedOn (model0.B 4 ++ [step0.q]) 9000000000000 (model0.caps 4) (model0.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7515000000000], [735000000000]) (some (2, 0, 3))
      (some (2, 1, 3)) (.next ([4545000000000, -9000000000000], [3705000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2970000000000, 9000000000000], [2970000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2235000000000, 9000000000000],
      [5280000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [2970000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-735000000000],
      [8250000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3705000000000, -9000000000000],
      [8250000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2970000000000,
      -9000000000000], [5940000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([-5280000000000, 9000000000000], [7515000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded0_5 : ExcludedOn (model0.B 5 ++ [step0.q]) 9000000000000 (model0.caps 5) (model0.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_6 : ExcludedOn (model0.B 6 ++ [step0.q]) 9000000000000 (model0.caps 6) (model0.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded0_7 : ExcludedOn (model0.B 7 ++ [step0.q]) 9000000000000 (model0.caps 7) (model0.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded0_1
    · exact excluded0_2
    · exact excluded0_3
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

theorem excluded1_1 : ExcludedOn (model1.B 1 ++ [step1.q]) 9000000000000 (model1.caps 1) (model1.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_2 : ExcludedOn (model1.B 2 ++ [step1.q]) 9000000000000 (model1.caps 2) (model1.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_3 : ExcludedOn (model1.B 3 ++ [step1.q]) 9000000000000 (model1.caps 3) (model1.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6030000000000, -9000000000000], [1845000000000,
      9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([2970000000000, 9000000000000],
      [2970000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([4095000000000,
      9000000000000], [4905000000000, -9000000000000]) (some (2, 3, 3)) (some (2, 3, 3)) (.next
      ([1125000000000], [7875000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([0],
      [2970000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([-1845000000000,
      -9000000000000], [7875000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-2970000000000,
      -9000000000000], [5940000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-4905000000000, 9000000000000], [9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-7875000000000], [9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3,
      1)) (some (0, 3, 1)) (some (0, 3, 1))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded1_4 : ExcludedOn (model1.B 4 ++ [step1.q]) 9000000000000 (model1.caps 4) (model1.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4905000000000, -9000000000000], [2970000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([2970000000000, 9000000000000],
      [2970000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2970000000000,
      9000000000000], [4905000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0,
      0], [2970000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-2970000000000,
      -9000000000000], [7875000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2970000000000, -9000000000000], [5940000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-4905000000000, 9000000000000], [7875000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded1_5 : ExcludedOn (model1.B 5 ++ [step1.q]) 9000000000000 (model1.caps 5) (model1.ord
    5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7875000000000], [1125000000000]) (some (3, 0,
      2)) (some (3, 1, 2)) (.next ([4905000000000, -9000000000000], [4095000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2970000000000, 9000000000000], [2970000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([1845000000000, 9000000000000],
      [6030000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [2970000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1125000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-4095000000000, -9000000000000],
      [9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2970000000000, -9000000000000],
      [5940000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-6030000000000,
      9000000000000], [7875000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded1_6 : ExcludedOn (model1.B 6 ++ [step1.q]) 9000000000000 (model1.caps 6) (model1.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded1_7 : ExcludedOn (model1.B 7 ++ [step1.q]) 9000000000000 (model1.caps 7) (model1.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded1_1
    · exact excluded1_2
    · exact excluded1_3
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
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_2 : ExcludedOn (model2.B 2 ++ [step2.q]) 9000000000000 (model2.caps 2) (model2.ord
    2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7155000000000, -9000000000000], [1845000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([6030000000000, -9000000000000],
      [1845000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([6030000000000,
      -9000000000000], [2970000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([2970000000000, 9000000000000], [2970000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3,
      1)) (.next ([4095000000000, 9000000000000], [4905000000000, -9000000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([1125000000000], [7875000000000]) (some (0, 3, 1)) (some (0, 3, 1))
      (.next ([0, 0], [2970000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-1845000000000, -9000000000000], [9000000000000, 0]) (some (0, 3, 1)) (some (0, 3, 2))
      (.next ([-1845000000000, -9000000000000], [7875000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-2970000000000, -9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (3, 3,
      2)) (.next ([-2970000000000, -9000000000000], [5940000000000, 18000000000000]) (some (3, 3,
      2)) (some (3, 3, 2)) (.next ([-4905000000000, 9000000000000], [9000000000000, 0]) (some (3, 3,
      2)) (some (3, 3, 2)) (.next ([-7875000000000], [9000000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.terminal (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded2_3 : ExcludedOn (model2.B 3 ++ [step2.q]) 9000000000000 (model2.caps 3) (model2.ord
    3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4905000000000, -9000000000000], [2970000000000,
      9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([2970000000000, 9000000000000],
      [2970000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([2970000000000,
      9000000000000], [4905000000000, -9000000000000]) (some (2, 3, 3)) (some (2, 3, 3)) (.next
      ([0], [2970000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next
      ([-2970000000000, -9000000000000], [7875000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-2970000000000, -9000000000000], [5940000000000, 18000000000000]) (some (0, 3, 1)) (some (0,
      3, 1)) (.next ([-4905000000000, 9000000000000], [7875000000000]) (some (0, 3, 1)) (some (0, 3,
      1)) (.terminal (some (0, 3, 1)) (some (0, 3, 1)) (some (0, 3, 1))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded2_4 : ExcludedOn (model2.B 4 ++ [step2.q]) 9000000000000 (model2.caps 4) (model2.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7875000000000], [1125000000000]) (some (2, 0,
      3)) (some (2, 1, 3)) (.next ([4905000000000, -9000000000000], [4095000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2970000000000, 9000000000000], [2970000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1845000000000, 9000000000000],
      [6030000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [2970000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-1125000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-4095000000000, -9000000000000],
      [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2970000000000,
      -9000000000000], [5940000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([-6030000000000, 9000000000000], [7875000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded2_5 : ExcludedOn (model2.B 5 ++ [step2.q]) 9000000000000 (model2.caps 5) (model2.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_6 : ExcludedOn (model2.B 6 ++ [step2.q]) 9000000000000 (model2.caps 6) (model2.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded2_7 : ExcludedOn (model2.B 7 ++ [step2.q]) 9000000000000 (model2.caps 7) (model2.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_2 : ExcludedOn (model3.B 2 ++ [step3.q]) 9000000000000 (model3.caps 2) (model3.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_3 : ExcludedOn (model3.B 3 ++ [step3.q]) 9000000000000 (model3.caps 3) (model3.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_4 : ExcludedOn (model3.B 4 ++ [step3.q]) 9000000000000 (model3.caps 4) (model3.ord
    4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5280000000000, -9000000000000], [2235000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([2970000000000, 9000000000000],
      [2970000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([3705000000000,
      9000000000000], [4545000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next
      ([735000000000], [7515000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [2970000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-2235000000000,
      -9000000000000], [7515000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2970000000000, -9000000000000], [5940000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-4545000000000, 9000000000000], [8250000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.next ([-7515000000000], [8250000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal
      (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded3_5 : ExcludedOn (model3.B 5 ++ [step3.q]) 9000000000000 (model3.caps 5) (model3.ord
    5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7515000000000], [750000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) (.next ([4545000000000, -9000000000000], [3720000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2970000000000, 9000000000000], [2970000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2220000000000, 9000000000000],
      [5295000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [2970000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-750000000000],
      [8265000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3720000000000, -9000000000000],
      [8265000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2970000000000, -9000000000000],
      [5940000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-5295000000000,
      9000000000000], [7515000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded3_6 : ExcludedOn (model3.B 6 ++ [step3.q]) 9000000000000 (model3.caps 6) (model3.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded3_7 : ExcludedOn (model3.B 7 ++ [step3.q]) 9000000000000 (model3.caps 7) (model3.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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

theorem excluded4_0 : ExcludedOn (model4.B 0 ++ [step4.q]) 9000000000000 (model4.caps 0) (model4.ord
    0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_1 : ExcludedOn (model4.B 1 ++ [step4.q]) 9000000000000 (model4.caps 1) (model4.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_3 : ExcludedOn (model4.B 3 ++ [step4.q]) 9000000000000 (model4.caps 3) (model4.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_4 : ExcludedOn (model4.B 4 ++ [step4.q]) 9000000000000 (model4.caps 4) (model4.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_5 : ExcludedOn (model4.B 5 ++ [step4.q]) 9000000000000 (model4.caps 5) (model4.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_6 : ExcludedOn (model4.B 6 ++ [step4.q]) 9000000000000 (model4.caps 6) (model4.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded4_7 : ExcludedOn (model4.B 7 ++ [step4.q]) 9000000000000 (model4.caps 7) (model4.ord
    7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2970000000000, 9000000000000], [3060000000000,
      -18000000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next ([2970000000000, 9000000000000],
      [3855000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([2175000000000, 0],
      [3855000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([2970000000000,
      9000000000000], [6030000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0,
      0], [6030000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-3060000000000, 18000000000000], [6030000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-3855000000000, 9000000000000], [6825000000000]) (some (4, 0, 2)) (some (4, 1,
      2)) (.next ([-3855000000000, 9000000000000], [6030000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([-6030000000000, 9000000000000], [9000000000000, 0]) (some (0, 1, 2))
      (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (den
      := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded4_0
    · exact excluded4_1
    · exact (hj rfl).elim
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

theorem excluded5_0 : ExcludedOn (model5.B 0 ++ [step5.q]) 9000000000000 (model5.caps 0) (model5.ord
    0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded5_1 : ExcludedOn (model5.B 1 ++ [step5.q]) 9000000000000 (model5.caps 1) (model5.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2970000000000, 9000000000000], [1530000000000,
      -9000000000000]) none none (.next ([2970000000000, 9000000000000], [2970000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([3816000000000, 9000000000000],
      [4500000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([846000000000, 0], [1530000000000,
      -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([846000000000], [3654000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0], [7470000000000, 9000000000000]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-1530000000000, 9000000000000], [4500000000000, 0]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-2970000000000, -9000000000000], [5940000000000,
      18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-4500000000000], [8316000000000,
      9000000000000]) (some (3, 1, 2)) none (.next ([-1530000000000, 9000000000000], [2376000000000,
      -9000000000000]) none none (.next ([-3654000000000], [4500000000000]) none none (.terminal
      none none none))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded5_3 : ExcludedOn (model5.B 3 ++ [step5.q]) 9000000000000 (model5.caps 3) (model5.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000], [684000000000, -9000000000000])
      (some (2, 0, 1)) (some (3, 0, 2)) (.next ([4500000000000], [3654000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([2970000000000, 9000000000000], [3060000000000, -18000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([846000000000, 0], [1530000000000, -9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2970000000000, 9000000000000], [6030000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1530000000000, -9000000000000],
      [3654000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [6030000000000,
      -9000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([-684000000000, 9000000000000],
      [5184000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3654000000000],
      [8154000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3060000000000, 18000000000000],
      [6030000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-1530000000000,
      9000000000000], [2376000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-6030000000000, 9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3654000000000, 0], [5184000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded5_0
    · exact excluded5_1
    · exact (hj rfl).elim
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

theorem excluded6_0 : ExcludedOn (model6.B 0 ++ [step6.q]) 9000000000000 (model6.caps 0) (model6.ord
    0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2056800000000, 3960000000000], [81600000000,
      -1980000000000]) (some (8, 2, 8)) (some (8, 2, 8)) fan6Owner0Part1)) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded6_1 : ExcludedOn (model6.B 1 ++ [step6.q]) 9000000000000 (model6.caps 1) (model6.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([405000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([3375000000000], [1530000000000]) none none (.next
      ([2970000000000, 9000000000000], [1530000000000, -9000000000000]) none none (.next
      ([2970000000000, 9000000000000], [2970000000000, 9000000000000]) none none (.next
      ([2565000000000, 9000000000000], [3375000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0], [7470000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0,
      -9000000000000], [405000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-1530000000000], [4905000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1530000000000,
      9000000000000], [4500000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2970000000000,
      -9000000000000], [5940000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3375000000000], [5940000000000, 9000000000000]) (some (3, 1, 2)) none (.terminal none none
      none))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded6_3 : ExcludedOn (model6.B 3 ++ [step6.q]) 9000000000000 (model6.caps 3) (model6.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_4 : ExcludedOn (model6.B 4 ++ [step6.q]) 9000000000000 (model6.caps 4) (model6.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_5 : ExcludedOn (model6.B 5 ++ [step6.q]) 9000000000000 (model6.caps 5) (model6.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_6 : ExcludedOn (model6.B 6 ++ [step6.q]) 9000000000000 (model6.caps 6) (model6.ord
    6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded6_7 : ExcludedOn (model6.B 7 ++ [step6.q]) 9000000000000 (model6.caps 7) (model6.ord
    7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([405000000000, -9000000000000], [0,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([3375000000000], [3060000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2970000000000, 9000000000000],
      [3060000000000, -18000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([3375000000000],
      [6030000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2970000000000, 9000000000000],
      [6030000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([405000000000,
      -9000000000000], [6030000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [6030000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([0,
      -9000000000000], [405000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-3060000000000,
      9000000000000], [6435000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-3060000000000, 18000000000000], [6030000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-6030000000000], [9405000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-6030000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-6030000000000, 0], [6435000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded6_0
    · exact excluded6_1
    · exact (hj rfl).elim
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

theorem excluded7_0 : ExcludedOn (model7.B 0 ++ [step7.q]) 9000000000000 (model7.caps 0) (model7.ord
    0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2056800000000, 3960000000000], [81600000000,
      -1980000000000]) (some (6, 2, 8)) (some (6, 2, 8)) fan7Owner0Part1)) (den := 9000000000000)
      (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded7_1 : ExcludedOn (model7.B 1 ++ [step7.q]) 9000000000000 (model7.caps 1) (model7.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2970000000000, 9000000000000], [1530000000000,
      -9000000000000]) none none (.next ([375000000000], [309000000000, -9000000000000]) (some (0,
      3, 2)) (some (0, 3, 2)) (.next ([2970000000000, 9000000000000], [2970000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([375000000000], [7779000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0], [7470000000000, 9000000000000]) (some (0, 3,
      2)) (some (0, 3, 2)) (.next ([-1530000000000, 9000000000000], [4500000000000, 0]) (some (0, 3,
      2)) (some (0, 3, 2)) (.next ([-309000000000, 9000000000000], [684000000000, -9000000000000])
      (some (0, 3, 2)) (some (3, 1, 2)) (.next ([-2970000000000, -9000000000000], [5940000000000,
      18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-7779000000000], [8154000000000])
      (some (3, 1, 2)) none (.terminal none none none))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded7_2 : ExcludedOn (model7.B 2 ++ [step7.q]) 9000000000000 (model7.caps 2) (model7.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded7_3 : ExcludedOn (model7.B 3 ++ [step7.q]) 9000000000000 (model7.caps 3) (model7.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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

theorem excluded7_7 : ExcludedOn (model7.B 7 ++ [step7.q]) 9000000000000 (model7.caps 7) (model7.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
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
    · exact excluded7_0
    · exact excluded7_1
    · exact excluded7_2
    · exact excluded7_3
    · exact excluded7_4
    · exact excluded7_5
    · exact (hj rfl).elim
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

end Aown330000340000
end ConwaySoifer.Simplified.Certificates
