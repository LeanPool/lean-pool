/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint1100001200003
import LeanPool.ConwaySoifer.Simplified.Certificates.ArithmeticChecks.Sint1100001200003

/-!
# Sint 110000 120000 3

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sint110000120000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sint110000120000

theorem excluded24_0 : ExcludedOn (model24.B 0 ++ [step24.q]) 9000000000000 (model24.caps 0)
    (model24.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness24Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness24Owner0
  certify_fan

theorem excluded24_2 : ExcludedOn (model24.B 2 ++ [step24.q]) 9000000000000 (model24.caps 2)
    (model24.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair24_2

theorem excluded24_3 : ExcludedOn (model24.B 3 ++ [step24.q]) 9000000000000 (model24.caps 3)
    (model24.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair24_3

theorem excluded24_4 : ExcludedOn (model24.B 4 ++ [step24.q]) 9000000000000 (model24.caps 4)
    (model24.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair24_4

theorem excluded24_5 : ExcludedOn (model24.B 5 ++ [step24.q]) 9000000000000 (model24.caps 5)
    (model24.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair24_5

theorem excluded24_6 : ExcludedOn (model24.B 6 ++ [step24.q]) 9000000000000 (model24.caps 6)
    (model24.ord 6) 0 1 100 := by
  refine exclude_checkpoint orientationWitness24Owner6 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness24Owner6
  certify_fan

theorem excluded24_7 : ExcludedOn (model24.B 7 ++ [step24.q]) 9000000000000 (model24.caps 7)
    (model24.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair24_7

theorem excluded24_8 : ExcludedOn (model24.B 8 ++ [step24.q]) 9000000000000 (model24.caps 8)
    (model24.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair24_8

theorem excluded24_9 : ExcludedOn (model24.B 9 ++ [step24.q]) 9000000000000 (model24.caps 9)
    (model24.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair24_9

theorem checked24 : StepValid model24 9000000000000 step24 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded24_0
    · exact (hj rfl).elim
    · exact excluded24_2
    · exact excluded24_3
    · exact excluded24_4
    · exact excluded24_5
    · exact excluded24_6
    · exact excluded24_7
    · exact excluded24_8
    · exact excluded24_9
theorem next24 : model24.insert step24 = model25 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints24 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded25_0 : ExcludedOn (model25.B 0 ++ [step25.q]) 9000000000000 (model25.caps 0)
    (model25.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 8) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_0

theorem excluded25_1 : ExcludedOn (model25.B 1 ++ [step25.q]) 9000000000000 (model25.caps 1)
    (model25.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_1

theorem excluded25_2 : ExcludedOn (model25.B 2 ++ [step25.q]) 9000000000000 (model25.caps 2)
    (model25.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_2

theorem excluded25_3 : ExcludedOn (model25.B 3 ++ [step25.q]) 9000000000000 (model25.caps 3)
    (model25.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_3

theorem excluded25_4 : ExcludedOn (model25.B 4 ++ [step25.q]) 9000000000000 (model25.caps 4)
    (model25.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_4

theorem excluded25_5 : ExcludedOn (model25.B 5 ++ [step25.q]) 9000000000000 (model25.caps 5)
    (model25.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_5

theorem excluded25_6 : ExcludedOn (model25.B 6 ++ [step25.q]) 9000000000000 (model25.caps 6)
    (model25.ord 6) 0 1 100 := by
  refine exclude_checkpoint orientationWitness25Owner6 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness25Owner6
  certify_fan

theorem excluded25_7 : ExcludedOn (model25.B 7 ++ [step25.q]) 9000000000000 (model25.caps 7)
    (model25.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_7

theorem excluded25_8 : ExcludedOn (model25.B 8 ++ [step25.q]) 9000000000000 (model25.caps 8)
    (model25.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair25_8

theorem checked25 : StepValid model25 9000000000000 step25 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded25_0
    · exact excluded25_1
    · exact excluded25_2
    · exact excluded25_3
    · exact excluded25_4
    · exact excluded25_5
    · exact excluded25_6
    · exact excluded25_7
    · exact excluded25_8
    · exact (hj rfl).elim
theorem next25 : model25.insert step25 = model26 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints25 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded26_0 : ExcludedOn (model26.B 0 ++ [step26.q]) 9000000000000 (model26.caps 0)
    (model26.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness26Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness26Owner0
  certify_fan

theorem excluded26_2 : ExcludedOn (model26.B 2 ++ [step26.q]) 9000000000000 (model26.caps 2)
    (model26.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair26_2

theorem excluded26_3 : ExcludedOn (model26.B 3 ++ [step26.q]) 9000000000000 (model26.caps 3)
    (model26.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair26_3

theorem excluded26_4 : ExcludedOn (model26.B 4 ++ [step26.q]) 9000000000000 (model26.caps 4)
    (model26.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair26_4

theorem excluded26_5 : ExcludedOn (model26.B 5 ++ [step26.q]) 9000000000000 (model26.caps 5)
    (model26.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair26_5

private theorem excluded26_6CheckLeft :
    ExclusionHint.check
      (model26.B 6 ++ [step26.q])
      9000000000000
      (model26.caps 6)
      (model26.ord 6)
      12
      (.witnessedFan (.next
      ([2070000000000], [240000000000, 9000000000000]) (some (5, 1, 3)) (some (5, 1, 5)) (.next
      ([1875000000000], [495000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([825000000000],
      [300000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([750000000000, 0], [330000000000,
      -9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([990000000000, 9000000000000],
      [990000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next ([885000000000,
      -9000000000000], [1485000000000, 9000000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([2370000000000], [5865000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next ([495000000000,
      9000000000000], [1380000000000, -9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([2070000000000], [6990000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([990000000000,
      9000000000000], [7740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-240000000000,
      -9000000000000], [2310000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 3, 5)) (.next
      ([-495000000000], [2370000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-300000000000],
      [1125000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-330000000000, 9000000000000],
      [1080000000000, -9000000000000]) (some (0, 3, 5)) (some (1, 3, 5)) (.next ([-990000000000,
      -9000000000000], [1980000000000, 18000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1485000000000, -9000000000000], [2370000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-5865000000000], [8235000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-1380000000000,
      9000000000000], [1875000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-6990000000000],
      [9060000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-7740000000000, 0],
      [8730000000000, 9000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.terminal (some (1, 3, 5))
      (some (1, 3, 5)) (some (1, 3, 5)))))))))))))))))))))))))
      (0) (1633) (329400) = true := by
  certify_fan

private theorem excluded26_6CheckRight :
    ExclusionHint.check
      (model26.B 6 ++ [step26.q])
      9000000000000
      (model26.caps 6)
      (model26.ord 6)
      12
      (.witnessedFan (.next
      ([2070000000000], [240000000000, 9000000000000]) (some (5, 1, 3)) (some (5, 1, 5)) (.next
      ([1875000000000], [495000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([750000000000, 0],
      [330000000000, -9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([990000000000,
      9000000000000], [990000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next
      ([750000000000], [1320000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next ([885000000000,
      -9000000000000], [1485000000000, 9000000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([495000000000, 9000000000000], [1380000000000, -9000000000000]) (some (5, 2, 5)) (some (5, 2,
      5)) (.next ([2370000000000], [5865000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([2070000000000], [6990000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([990000000000,
      9000000000000], [7740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-240000000000,
      -9000000000000], [2310000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 3, 5)) (.next
      ([-495000000000], [2370000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-330000000000,
      9000000000000], [1080000000000, -9000000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next
      ([-990000000000, -9000000000000], [1980000000000, 18000000000000]) (some (0, 3, 5)) (some (1,
      3, 5)) (.next ([-1320000000000], [2070000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1485000000000, -9000000000000], [2370000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1380000000000, 9000000000000], [1875000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-5865000000000], [8235000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-6990000000000], [9060000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-7740000000000,
      0], [8730000000000, 9000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.terminal (some (1, 3,
      5)) (some (1, 3, 5)) (some (1, 3, 5)))))))))))))))))))))))))
      (1633) (3294) (329400) = true := by
  certify_fan

private theorem excluded26_6Check :
    ExclusionHint.check
      (model26.B 6 ++ [step26.q])
      9000000000000
      (model26.caps 6)
      (model26.ord 6)
      12
      (.split (0) (1633) (3294) (329400) (.witnessedFan (.next
      ([2070000000000], [240000000000, 9000000000000]) (some (5, 1, 3)) (some (5, 1, 5)) (.next
      ([1875000000000], [495000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([825000000000],
      [300000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([750000000000, 0], [330000000000,
      -9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([990000000000, 9000000000000],
      [990000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next ([885000000000,
      -9000000000000], [1485000000000, 9000000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([2370000000000], [5865000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next ([495000000000,
      9000000000000], [1380000000000, -9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([2070000000000], [6990000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([990000000000,
      9000000000000], [7740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-240000000000,
      -9000000000000], [2310000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 3, 5)) (.next
      ([-495000000000], [2370000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-300000000000],
      [1125000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-330000000000, 9000000000000],
      [1080000000000, -9000000000000]) (some (0, 3, 5)) (some (1, 3, 5)) (.next ([-990000000000,
      -9000000000000], [1980000000000, 18000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1485000000000, -9000000000000], [2370000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-5865000000000], [8235000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-1380000000000,
      9000000000000], [1875000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-6990000000000],
      [9060000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-7740000000000, 0],
      [8730000000000, 9000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.terminal (some (1, 3, 5))
      (some (1, 3, 5)) (some (1, 3, 5))))))))))))))))))))))))) (.witnessedFan (.next
      ([2070000000000], [240000000000, 9000000000000]) (some (5, 1, 3)) (some (5, 1, 5)) (.next
      ([1875000000000], [495000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([750000000000, 0],
      [330000000000, -9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([990000000000,
      9000000000000], [990000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next
      ([750000000000], [1320000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next ([885000000000,
      -9000000000000], [1485000000000, 9000000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([495000000000, 9000000000000], [1380000000000, -9000000000000]) (some (5, 2, 5)) (some (5, 2,
      5)) (.next ([2370000000000], [5865000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([2070000000000], [6990000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([990000000000,
      9000000000000], [7740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-240000000000,
      -9000000000000], [2310000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 3, 5)) (.next
      ([-495000000000], [2370000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-330000000000,
      9000000000000], [1080000000000, -9000000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next
      ([-990000000000, -9000000000000], [1980000000000, 18000000000000]) (some (0, 3, 5)) (some (1,
      3, 5)) (.next ([-1320000000000], [2070000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1485000000000, -9000000000000], [2370000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1380000000000, 9000000000000], [1875000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-5865000000000], [8235000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-6990000000000], [9060000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-7740000000000,
      0], [8730000000000, 9000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.terminal (some (1, 3,
      5)) (some (1, 3, 5)) (some (1, 3, 5))))))))))))))))))))))))))
      0 1 100 = true := by
  as_aux_lemma =>
    exact split_check_of_checks (by decide) (by decide) (by decide)
      excluded26_6CheckLeft excluded26_6CheckRight

theorem excluded26_6 : ExcludedOn (model26.B 6 ++ [step26.q]) 9000000000000 (model26.caps 6)
    (model26.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.split (0) (1633) (3294) (329400) (.witnessedFan (.next
      ([2070000000000], [240000000000, 9000000000000]) (some (5, 1, 3)) (some (5, 1, 5)) (.next
      ([1875000000000], [495000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([825000000000],
      [300000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([750000000000, 0], [330000000000,
      -9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([990000000000, 9000000000000],
      [990000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next ([885000000000,
      -9000000000000], [1485000000000, 9000000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([2370000000000], [5865000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next ([495000000000,
      9000000000000], [1380000000000, -9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([2070000000000], [6990000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([990000000000,
      9000000000000], [7740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-240000000000,
      -9000000000000], [2310000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 3, 5)) (.next
      ([-495000000000], [2370000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-300000000000],
      [1125000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-330000000000, 9000000000000],
      [1080000000000, -9000000000000]) (some (0, 3, 5)) (some (1, 3, 5)) (.next ([-990000000000,
      -9000000000000], [1980000000000, 18000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1485000000000, -9000000000000], [2370000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-5865000000000], [8235000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-1380000000000,
      9000000000000], [1875000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-6990000000000],
      [9060000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-7740000000000, 0],
      [8730000000000, 9000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.terminal (some (1, 3, 5))
      (some (1, 3, 5)) (some (1, 3, 5))))))))))))))))))))))))) (.witnessedFan (.next
      ([2070000000000], [240000000000, 9000000000000]) (some (5, 1, 3)) (some (5, 1, 5)) (.next
      ([1875000000000], [495000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([750000000000, 0],
      [330000000000, -9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([990000000000,
      9000000000000], [990000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next
      ([750000000000], [1320000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next ([885000000000,
      -9000000000000], [1485000000000, 9000000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([495000000000, 9000000000000], [1380000000000, -9000000000000]) (some (5, 2, 5)) (some (5, 2,
      5)) (.next ([2370000000000], [5865000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next
      ([2070000000000], [6990000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([990000000000,
      9000000000000], [7740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([0, 0],
      [990000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-240000000000,
      -9000000000000], [2310000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 3, 5)) (.next
      ([-495000000000], [2370000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-330000000000,
      9000000000000], [1080000000000, -9000000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next
      ([-990000000000, -9000000000000], [1980000000000, 18000000000000]) (some (0, 3, 5)) (some (1,
      3, 5)) (.next ([-1320000000000], [2070000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1485000000000, -9000000000000], [2370000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-1380000000000, 9000000000000], [1875000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-5865000000000], [8235000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next
      ([-6990000000000], [9060000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.next ([-7740000000000,
      0], [8730000000000, 9000000000000]) (some (1, 3, 5)) (some (1, 3, 5)) (.terminal (some (1, 3,
      5)) (some (1, 3, 5)) (some (1, 3, 5)))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact excluded26_6Check

theorem excluded26_7 : ExcludedOn (model26.B 7 ++ [step26.q]) 9000000000000 (model26.caps 7)
    (model26.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair26_7

theorem excluded26_8 : ExcludedOn (model26.B 8 ++ [step26.q]) 9000000000000 (model26.caps 8)
    (model26.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair26_8

theorem excluded26_9 : ExcludedOn (model26.B 9 ++ [step26.q]) 9000000000000 (model26.caps 9)
    (model26.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair26_9

theorem checked26 : StepValid model26 9000000000000 step26 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded26_0
    · exact (hj rfl).elim
    · exact excluded26_2
    · exact excluded26_3
    · exact excluded26_4
    · exact excluded26_5
    · exact excluded26_6
    · exact excluded26_7
    · exact excluded26_8
    · exact excluded26_9
theorem next26 : model26.insert step26 = model27 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints26 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded27_0 : ExcludedOn (model27.B 0 ++ [step27.q]) 9000000000000 (model27.caps 0)
    (model27.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 8) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_0

theorem excluded27_1 : ExcludedOn (model27.B 1 ++ [step27.q]) 9000000000000 (model27.caps 1)
    (model27.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_1

theorem excluded27_2 : ExcludedOn (model27.B 2 ++ [step27.q]) 9000000000000 (model27.caps 2)
    (model27.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_2

theorem excluded27_3 : ExcludedOn (model27.B 3 ++ [step27.q]) 9000000000000 (model27.caps 3)
    (model27.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_3

theorem excluded27_5 : ExcludedOn (model27.B 5 ++ [step27.q]) 9000000000000 (model27.caps 5)
    (model27.ord 5) 0 1 100 := by
  refine exclude_checkpoint orientationWitness27Owner5 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness27Owner5
  certify_fan

theorem excluded27_6 : ExcludedOn (model27.B 6 ++ [step27.q]) 9000000000000 (model27.caps 6)
    (model27.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_6

theorem excluded27_7 : ExcludedOn (model27.B 7 ++ [step27.q]) 9000000000000 (model27.caps 7)
    (model27.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_7

theorem excluded27_8 : ExcludedOn (model27.B 8 ++ [step27.q]) 9000000000000 (model27.caps 8)
    (model27.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_8

theorem excluded27_9 : ExcludedOn (model27.B 9 ++ [step27.q]) 9000000000000 (model27.caps 9)
    (model27.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair27_9

theorem checked27 : StepValid model27 9000000000000 step27 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded27_0
    · exact excluded27_1
    · exact excluded27_2
    · exact excluded27_3
    · exact (hj rfl).elim
    · exact excluded27_5
    · exact excluded27_6
    · exact excluded27_7
    · exact excluded27_8
    · exact excluded27_9
theorem next27 : model27.insert step27 = model28 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints27 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded28_1 : ExcludedOn (model28.B 1 ++ [step28.q]) 9000000000000 (model28.caps 1)
    (model28.ord 1) 0 1 100 := by
  refine exclude_checkpoint orientationWitness28Owner1 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness28Owner1
  certify_fan

theorem excluded28_2 : ExcludedOn (model28.B 2 ++ [step28.q]) 9000000000000 (model28.caps 2)
    (model28.ord 2) 0 1 100 := by
  refine exclude_checkpoint orientationWitness28Owner2 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness28Owner2
  certify_fan

private theorem excluded28_3CheckLeft :
    ExclusionHint.check
      (model28.B 3 ++ [step28.q])
      9000000000000
      (model28.caps 3)
      (model28.ord 3)
      12
      (.witnessedFan (.next ([375000000000,
      -9000000000000], [0, 9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next
      ([6750000000000], [1365000000000]) (some (3, 0, 4)) (some (3, 1, 4)) (.next ([3000000000000],
      [885000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([990000000000], [375000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([3885000000000], [4125000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([2895000000000, -9000000000000], [5115000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2520000000000], [5115000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([0], [990000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 4, 2))
      (.next ([0, -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-1365000000000], [8115000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-885000000000],
      [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [1365000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))
      (0) (2275) (324600) = true := by
  certify_fan

private theorem excluded28_3CheckRight :
    ExclusionHint.check
      (model28.B 3 ++ [step28.q])
      9000000000000
      (model28.caps 3)
      (model28.ord 3)
      12
      (.split
      (589225) (797975) (840714) (84071400) (.witnessedFan (.next ([7125000000000], [990000000000,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([6750000000000], [1365000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([375000000000, -9000000000000], [0, 9000000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([3000000000000], [885000000000]) (some (3, 0, 4))
      (some (3, 1, 4)) (.next ([990000000000], [375000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([3885000000000], [4125000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([2895000000000, -9000000000000], [5115000000000, 9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([2520000000000], [5115000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0], [990000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 4, 2)) (.next ([-990000000000,
      -9000000000000], [8115000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-1365000000000], [8115000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0,
      -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-885000000000],
      [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [1365000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))))
      (.witnessedFan (.next ([7125000000000], [990000000000, 9000000000000]) (some (2, 0, 4)) (some
      (3, 0, 4)) (.next ([6750000000000], [1365000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([3000000000000], [885000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([375000000000,
      -9000000000000], [0, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000],
      [375000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([3885000000000], [4125000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2895000000000, -9000000000000], [5115000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2520000000000], [5115000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0], [990000000000, 9000000000000]) (some (3, 1, 2))
      (some (3, 4, 2)) (.next ([-990000000000, -9000000000000], [8115000000000, 9000000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1365000000000], [8115000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-885000000000], [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([0, -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-375000000000], [1365000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000],
      [8010000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000],
      [8010000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2))))))))))))))))))))))
      (2275) (3246) (324600) = true := by
  rfl

private theorem excluded28_3Check :
    ExclusionHint.check
      (model28.B 3 ++ [step28.q])
      9000000000000
      (model28.caps 3)
      (model28.ord 3)
      12
      (.split (0) (2275) (3246) (324600) (.witnessedFan (.next ([375000000000,
      -9000000000000], [0, 9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next
      ([6750000000000], [1365000000000]) (some (3, 0, 4)) (some (3, 1, 4)) (.next ([3000000000000],
      [885000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([990000000000], [375000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([3885000000000], [4125000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([2895000000000, -9000000000000], [5115000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2520000000000], [5115000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([0], [990000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 4, 2))
      (.next ([0, -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-1365000000000], [8115000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-885000000000],
      [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [1365000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2))))))))))))))))))) (.split
      (589225) (797975) (840714) (84071400) (.witnessedFan (.next ([7125000000000], [990000000000,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([6750000000000], [1365000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([375000000000, -9000000000000], [0, 9000000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([3000000000000], [885000000000]) (some (3, 0, 4))
      (some (3, 1, 4)) (.next ([990000000000], [375000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([3885000000000], [4125000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([2895000000000, -9000000000000], [5115000000000, 9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([2520000000000], [5115000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0], [990000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 4, 2)) (.next ([-990000000000,
      -9000000000000], [8115000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-1365000000000], [8115000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0,
      -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-885000000000],
      [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [1365000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))))
      (.witnessedFan (.next ([7125000000000], [990000000000, 9000000000000]) (some (2, 0, 4)) (some
      (3, 0, 4)) (.next ([6750000000000], [1365000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([3000000000000], [885000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([375000000000,
      -9000000000000], [0, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000],
      [375000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([3885000000000], [4125000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2895000000000, -9000000000000], [5115000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2520000000000], [5115000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0], [990000000000, 9000000000000]) (some (3, 1, 2))
      (some (3, 4, 2)) (.next ([-990000000000, -9000000000000], [8115000000000, 9000000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1365000000000], [8115000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-885000000000], [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([0, -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-375000000000], [1365000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000],
      [8010000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000],
      [8010000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2)))))))))))))))))))))))
      0 1 100 = true := by
  as_aux_lemma =>
    exact split_check_of_checks (by decide) (by decide) (by decide)
      excluded28_3CheckLeft excluded28_3CheckRight

theorem excluded28_3 : ExcludedOn (model28.B 3 ++ [step28.q]) 9000000000000 (model28.caps 3)
    (model28.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.split (0) (2275) (3246) (324600) (.witnessedFan (.next ([375000000000,
      -9000000000000], [0, 9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next
      ([6750000000000], [1365000000000]) (some (3, 0, 4)) (some (3, 1, 4)) (.next ([3000000000000],
      [885000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([990000000000], [375000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([3885000000000], [4125000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([2895000000000, -9000000000000], [5115000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2520000000000], [5115000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([0], [990000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 4, 2))
      (.next ([0, -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-1365000000000], [8115000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-885000000000],
      [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [1365000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2))))))))))))))))))) (.split
      (589225) (797975) (840714) (84071400) (.witnessedFan (.next ([7125000000000], [990000000000,
      9000000000000]) (some (2, 0, 4)) (some (3, 0, 4)) (.next ([6750000000000], [1365000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([375000000000, -9000000000000], [0, 9000000000000])
      (some (3, 0, 4)) (some (3, 0, 4)) (.next ([3000000000000], [885000000000]) (some (3, 0, 4))
      (some (3, 1, 4)) (.next ([990000000000], [375000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([3885000000000], [4125000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([2895000000000, -9000000000000], [5115000000000, 9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([2520000000000], [5115000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0], [990000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 4, 2)) (.next ([-990000000000,
      -9000000000000], [8115000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-1365000000000], [8115000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0,
      -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-885000000000],
      [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [1365000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000], [8010000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4, 2)))))))))))))))))))))
      (.witnessedFan (.next ([7125000000000], [990000000000, 9000000000000]) (some (2, 0, 4)) (some
      (3, 0, 4)) (.next ([6750000000000], [1365000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next
      ([3000000000000], [885000000000]) (some (3, 0, 4)) (some (3, 0, 4)) (.next ([375000000000,
      -9000000000000], [0, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([990000000000],
      [375000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([3885000000000], [4125000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2895000000000, -9000000000000], [5115000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2520000000000], [5115000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0], [990000000000, 9000000000000]) (some (3, 1, 2))
      (some (3, 4, 2)) (.next ([-990000000000, -9000000000000], [8115000000000, 9000000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-1365000000000], [8115000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-885000000000], [3885000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([0, -9000000000000], [375000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([-375000000000], [1365000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-4125000000000],
      [8010000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5115000000000, -9000000000000],
      [8010000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-5115000000000], [7635000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 4, 2)) (some (0, 4,
      2))))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact excluded28_3Check

theorem excluded28_4 : ExcludedOn (model28.B 4 ++ [step28.q]) 9000000000000 (model28.caps 4)
    (model28.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair28_4

theorem excluded28_5 : ExcludedOn (model28.B 5 ++ [step28.q]) 9000000000000 (model28.caps 5)
    (model28.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair28_5

theorem excluded28_6 : ExcludedOn (model28.B 6 ++ [step28.q]) 9000000000000 (model28.caps 6)
    (model28.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair28_6

theorem excluded28_7 : ExcludedOn (model28.B 7 ++ [step28.q]) 9000000000000 (model28.caps 7)
    (model28.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair28_7

theorem excluded28_8 : ExcludedOn (model28.B 8 ++ [step28.q]) 9000000000000 (model28.caps 8)
    (model28.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair28_8

theorem excluded28_9 : ExcludedOn (model28.B 9 ++ [step28.q]) 9000000000000 (model28.caps 9)
    (model28.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair28_9

theorem checked28 : StepValid model28 9000000000000 step28 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact excluded28_1
    · exact excluded28_2
    · exact excluded28_3
    · exact excluded28_4
    · exact excluded28_5
    · exact excluded28_6
    · exact excluded28_7
    · exact excluded28_8
    · exact excluded28_9
theorem next28 : model28.insert step28 = model29 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints28 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded29_1 : ExcludedOn (model29.B 1 ++ [step29.q]) 9000000000000 (model29.caps 1)
    (model29.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair29_1

theorem excluded29_2 : ExcludedOn (model29.B 2 ++ [step29.q]) 9000000000000 (model29.caps 2)
    (model29.ord 2) 0 1 100 := by
  refine exclude_checkpoint orientationWitness29Owner2 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness29Owner2
  certify_fan

theorem excluded29_3 : ExcludedOn (model29.B 3 ++ [step29.q]) 9000000000000 (model29.caps 3)
    (model29.ord 3) 0 1 100 := by
  refine exclude_checkpoint orientationWitness29Owner3 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness29Owner3
  certify_fan

theorem excluded29_4 : ExcludedOn (model29.B 4 ++ [step29.q]) 9000000000000 (model29.caps 4)
    (model29.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair29_4

theorem excluded29_5 : ExcludedOn (model29.B 5 ++ [step29.q]) 9000000000000 (model29.caps 5)
    (model29.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair29_5

theorem excluded29_6 : ExcludedOn (model29.B 6 ++ [step29.q]) 9000000000000 (model29.caps 6)
    (model29.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair29_6

theorem excluded29_7 : ExcludedOn (model29.B 7 ++ [step29.q]) 9000000000000 (model29.caps 7)
    (model29.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair29_7

theorem excluded29_8 : ExcludedOn (model29.B 8 ++ [step29.q]) 9000000000000 (model29.caps 8)
    (model29.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair29_8

theorem excluded29_9 : ExcludedOn (model29.B 9 ++ [step29.q]) 9000000000000 (model29.caps 9)
    (model29.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair29_9

theorem checked29 : StepValid model29 9000000000000 step29 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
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
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints29 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded30_1 : ExcludedOn (model30.B 1 ++ [step30.q]) 9000000000000 (model30.caps 1)
    (model30.ord 1) 0 1 100 := by
  refine exclude_checkpoint orientationWitness30Owner1 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness30Owner1
  certify_fan

theorem excluded30_2 : ExcludedOn (model30.B 2 ++ [step30.q]) 9000000000000 (model30.caps 2)
    (model30.ord 2) 0 1 100 := by
  refine exclude_checkpoint orientationWitness30Owner2 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness30Owner2
  certify_fan

theorem excluded30_3 : ExcludedOn (model30.B 3 ++ [step30.q]) 9000000000000 (model30.caps 3)
    (model30.ord 3) 0 1 100 := by
  refine exclude_checkpoint orientationWitness30Owner3 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness30Owner3
  certify_fan

theorem excluded30_4 : ExcludedOn (model30.B 4 ++ [step30.q]) 9000000000000 (model30.caps 4)
    (model30.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair30_4

theorem excluded30_5 : ExcludedOn (model30.B 5 ++ [step30.q]) 9000000000000 (model30.caps 5)
    (model30.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair30_5

theorem excluded30_6 : ExcludedOn (model30.B 6 ++ [step30.q]) 9000000000000 (model30.caps 6)
    (model30.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair30_6

theorem excluded30_7 : ExcludedOn (model30.B 7 ++ [step30.q]) 9000000000000 (model30.caps 7)
    (model30.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair30_7

theorem excluded30_8 : ExcludedOn (model30.B 8 ++ [step30.q]) 9000000000000 (model30.caps 8)
    (model30.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair30_8

theorem excluded30_9 : ExcludedOn (model30.B 9 ++ [step30.q]) 9000000000000 (model30.caps 9)
    (model30.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair30_9

theorem checked30 : StepValid model30 9000000000000 step30 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact excluded30_1
    · exact excluded30_2
    · exact excluded30_3
    · exact excluded30_4
    · exact excluded30_5
    · exact excluded30_6
    · exact excluded30_7
    · exact excluded30_8
    · exact excluded30_9
theorem next30 : model30.insert step30 = model31 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints30 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded31_0 : ExcludedOn (model31.B 0 ++ [step31.q]) 9000000000000 (model31.caps 0)
    (model31.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair31_0

theorem excluded31_1 : ExcludedOn (model31.B 1 ++ [step31.q]) 9000000000000 (model31.caps 1)
    (model31.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair31_1

theorem excluded31_2 : ExcludedOn (model31.B 2 ++ [step31.q]) 9000000000000 (model31.caps 2)
    (model31.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair31_2

theorem excluded31_3 : ExcludedOn (model31.B 3 ++ [step31.q]) 9000000000000 (model31.caps 3)
    (model31.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair31_3

theorem excluded31_4 : ExcludedOn (model31.B 4 ++ [step31.q]) 9000000000000 (model31.caps 4)
    (model31.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair31_4

theorem excluded31_5 : ExcludedOn (model31.B 5 ++ [step31.q]) 9000000000000 (model31.caps 5)
    (model31.ord 5) 0 1 100 := by
  refine exclude_checkpoint orientationWitness31Owner5 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness31Owner5
  certify_fan

theorem excluded31_6 : ExcludedOn (model31.B 6 ++ [step31.q]) 9000000000000 (model31.caps 6)
    (model31.ord 6) 0 1 100 := by
  refine exclude_checkpoint orientationWitness31Owner6 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness31Owner6
  certify_fan

theorem excluded31_7 : ExcludedOn (model31.B 7 ++ [step31.q]) 9000000000000 (model31.caps 7)
    (model31.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair31_7

theorem excluded31_8 : ExcludedOn (model31.B 8 ++ [step31.q]) 9000000000000 (model31.caps 8)
    (model31.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair31_8

theorem checked31 : StepValid model31 9000000000000 step31 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded31_0
    · exact excluded31_1
    · exact excluded31_2
    · exact excluded31_3
    · exact excluded31_4
    · exact excluded31_5
    · exact excluded31_6
    · exact excluded31_7
    · exact excluded31_8
    · exact (hj rfl).elim
theorem next31 : model31.insert step31 = model32 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints31 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

end Sint110000120000
end ConwaySoifer.Simplified.Certificates
