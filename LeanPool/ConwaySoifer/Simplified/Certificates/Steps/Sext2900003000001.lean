/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext290000300000
import LeanPool.ConwaySoifer.Simplified.Certificates.ArithmeticChecks.Sext2900003000001

/-!
# Sext 290000 300000 1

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext290000300000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext290000300000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part0 : FanWitness := (.next ([-2175000000000], [6300000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) (.next ([-1305000000000], [3345000000000]) (some (10, 3, 6)) (some (10, 3, 6))
    (.next ([-1170000000000], [2865000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-1305000000000], [3150000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-1110000000000], [2610000000000]) (some (10, 3, 6)) (some (10, 3, 10)) (.next
    ([-135000000000], [285000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([-555000000000],
    [1110000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([-750000000000], [1305000000000])
    (some (10, 3, 10)) (some (10, 3, 10)) (.next ([-1845000000000], [3150000000000]) (some (10, 3,
    10)) (some (10, 3, 10)) (.next ([-1455000000000], [2475000000000]) (some (1, 3, 10)) (some (1,
    3, 10)) (.next ([-615000000000], [1020000000000]) (some (1, 3, 10)) (some (1, 3, 10)) (.next
    ([-2040000000000], [3345000000000]) (some (1, 3, 10)) (some (1, 3, 10)) (.next ([-375000000000],
    [600000000000]) (some (1, 3, 10)) (some (1, 3, 10)) (.next ([-1290000000000], [2040000000000])
    (some (1, 3, 10)) (some (1, 4, 10)) (.next ([-1650000000000], [2475000000000]) (some (1, 4, 10))
    (some (1, 4, 10)) (.next ([-1290000000000], [1845000000000]) (some (1, 4, 10)) (some (1, 4, 10))
    (.next ([-4770000000000], [5805000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-4965000000000], [6000000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-5250000000000], [6150000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-1860000000000], [2055000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-4995000000000], [5430000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-5190000000000], [5625000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-5475000000000], [5775000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-6270000000000], [6555000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.terminal (some (1, 4,
    10)) (some (1, 4, 10)) (some (1, 4, 10)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part1 : FanWitness := (.next ([1035000000000], [4770000000000]) (some (10, 3, 4))
    (some (10, 3, 4)) (.next ([1035000000000], [4965000000000]) (some (10, 3, 4)) (some (10, 3, 4))
    (.next ([900000000000], [5250000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next
    ([195000000000], [1860000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([435000000000],
    [4995000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([435000000000], [5190000000000])
    (some (10, 3, 4)) (some (10, 3, 5)) (.next ([300000000000], [5475000000000]) (some (10, 3, 5))
    (some (10, 3, 5)) (.next ([285000000000], [6270000000000]) (some (10, 3, 5)) (some (10, 3, 5))
    (.next ([0], [2055000000000]) (some (10, 3, 5)) (some (10, 3, 5)) (.next ([-270000000000],
    [8115000000000]) (some (10, 3, 5)) (some (10, 3, 6)) (.next ([-315000000000], [6495000000000])
    (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-150000000000], [1725000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) (.next ([-195000000000], [2055000000000]) (some (10, 3, 6)) (some (10, 3, 6))
    (.next ([-870000000000], [8340000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-825000000000], [6825000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-1020000000000],
    [6825000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-345000000000], [1920000000000])
    (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-1425000000000], [7050000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) (.next ([-1620000000000], [7050000000000]) (some (10, 3, 6)) (some (10, 3, 6))
    (.next ([-1575000000000], [6270000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-1575000000000], [6075000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-135000000000],
    [480000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-555000000000], [1845000000000])
    (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-2175000000000], [6495000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) fan11Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part2 : FanWitness := (.next ([1575000000000], [345000000000]) (some (10, 2, 4))
    (some (10, 2, 4)) (.next ([5625000000000], [1425000000000]) (some (10, 2, 4)) (some (10, 2, 4))
    (.next ([5430000000000], [1620000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
    ([4695000000000], [1575000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([4500000000000],
    [1575000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([345000000000], [135000000000])
    (some (10, 2, 4)) (some (10, 3, 4)) (.next ([1290000000000], [555000000000]) (some (10, 3, 4))
    (some (10, 3, 4)) (.next ([4320000000000], [2175000000000]) (some (10, 3, 4)) (some (10, 3, 4))
    (.next ([4125000000000], [2175000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next
    ([2040000000000], [1305000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([1695000000000],
    [1170000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([1845000000000], [1305000000000])
    (some (10, 3, 4)) (some (10, 3, 4)) (.next ([1500000000000], [1110000000000]) (some (10, 3, 4))
    (some (10, 3, 4)) (.next ([150000000000], [135000000000]) (some (10, 3, 4)) (some (10, 3, 4))
    (.next ([555000000000], [555000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next
    ([555000000000], [750000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([1305000000000],
    [1845000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([1020000000000], [1455000000000])
    (some (10, 3, 4)) (some (10, 3, 4)) (.next ([405000000000], [615000000000]) (some (10, 3, 4))
    (some (10, 3, 4)) (.next ([1305000000000], [2040000000000]) (some (10, 3, 4)) (some (10, 3, 4))
    (.next ([225000000000], [375000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next
    ([750000000000], [1290000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([825000000000],
    [1650000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([555000000000], [1290000000000])
    (some (10, 3, 4)) (some (10, 3, 4)) fan11Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan12Owner0Part0 : FanWitness := (.next ([-4425000000000], [9750000000000]) (some (0, 10, 6))
    (some (0, 10, 6)) (.next ([-135000000000], [285000000000]) (some (0, 10, 6)) (some (0, 10, 6))
    (.next ([-4710000000000], [9900000000000]) (some (0, 10, 6)) (some (0, 10, 7)) (.next
    ([-555000000000], [1110000000000]) (some (0, 10, 7)) (some (0, 10, 7)) (.next ([-5730000000000],
    [10305000000000]) (some (0, 10, 7)) (some (1, 10, 7)) (.next ([-750000000000], [1305000000000])
    (some (1, 10, 7)) (some (1, 10, 7)) (.next ([-1455000000000], [2475000000000]) (some (1, 10, 7))
    (some (1, 10, 7)) (.next ([-615000000000], [1020000000000]) (some (1, 10, 7)) (some (1, 10, 7))
    (.next ([-375000000000], [600000000000]) (some (1, 10, 7)) (some (1, 10, 8)) (.next
    ([-6285000000000], [9750000000000]) (some (1, 10, 8)) (some (1, 10, 8)) (.next
    ([-6285000000000], [9555000000000]) (some (1, 10, 8)) (some (1, 10, 8)) (.next
    ([-1650000000000], [2475000000000]) (some (1, 10, 8)) (some (1, 10, 8)) (.next
    ([-5535000000000], [8250000000000]) (some (1, 10, 8)) (some (1, 10, 8)) (.next
    ([-5730000000000], [8445000000000]) (some (1, 10, 8)) (some (1, 10, 8)) (.next
    ([-4770000000000], [5805000000000]) (some (1, 10, 8)) (some (10, 10, 8)) (.next
    ([-4965000000000], [6000000000000]) (some (10, 10, 8)) (some (10, 10, 8)) (.next
    ([-4125000000000], [4890000000000]) (some (10, 10, 8)) (some (10, 10, 8)) (.next
    ([-5250000000000], [6150000000000]) (some (10, 4, 8)) (some (10, 4, 8)) (.next
    ([-3750000000000], [4290000000000]) (some (10, 4, 8)) (some (10, 4, 8)) (.next
    ([-1860000000000], [2055000000000]) (some (10, 4, 8)) (some (10, 4, 8)) (.next
    ([-4995000000000], [5430000000000]) (some (10, 4, 8)) (some (10, 4, 8)) (.next
    ([-5190000000000], [5625000000000]) (some (10, 4, 8)) (some (10, 4, 8)) (.next
    ([-5475000000000], [5775000000000]) (some (10, 4, 8)) (some (10, 4, 8)) (.next
    ([-6270000000000], [6555000000000]) (some (10, 4, 8)) (some (10, 4, 8)) (.terminal (some (10, 4,
    8)) (some (10, 4, 8)) (some (10, 4, 8)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan12Owner0Part1 : FanWitness := (.next ([765000000000], [4125000000000]) (some (9, 10, 4))
    (some (9, 10, 4)) (.next ([900000000000], [5250000000000]) (some (9, 10, 4)) (some (9, 10, 4))
    (.next ([540000000000], [3750000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next
    ([195000000000], [1860000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next ([435000000000],
    [4995000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next ([435000000000], [5190000000000])
    (some (9, 10, 4)) (some (9, 10, 5)) (.next ([300000000000], [5475000000000]) (some (9, 10, 5))
    (some (9, 10, 5)) (.next ([285000000000], [6270000000000]) (some (9, 10, 5)) (some (9, 10, 5))
    (.next ([0], [2055000000000]) (some (9, 10, 5)) (some (9, 10, 5)) (.next ([-315000000000],
    [6495000000000]) (some (0, 10, 5)) (some (0, 10, 6)) (.next ([-150000000000], [1725000000000])
    (some (0, 10, 6)) (some (0, 10, 6)) (.next ([-195000000000], [2055000000000]) (some (0, 10, 6))
    (some (0, 10, 6)) (.next ([-825000000000], [6825000000000]) (some (0, 10, 6)) (some (0, 10, 6))
    (.next ([-1020000000000], [6825000000000]) (some (0, 10, 6)) (some (0, 10, 6)) (.next
    ([-345000000000], [1920000000000]) (some (0, 10, 6)) (some (0, 10, 6)) (.next ([-1425000000000],
    [7050000000000]) (some (0, 10, 6)) (some (0, 10, 6)) (.next ([-1620000000000], [7050000000000])
    (some (0, 10, 6)) (some (0, 10, 6)) (.next ([-1575000000000], [6270000000000]) (some (0, 10, 6))
    (some (0, 10, 6)) (.next ([-1575000000000], [6075000000000]) (some (0, 10, 6)) (some (0, 10, 6))
    (.next ([-135000000000], [480000000000]) (some (0, 10, 6)) (some (0, 10, 6)) (.next
    ([-2175000000000], [6495000000000]) (some (0, 10, 6)) (some (0, 10, 6)) (.next
    ([-2175000000000], [6300000000000]) (some (0, 10, 6)) (some (0, 10, 6)) (.next
    ([-1110000000000], [2610000000000]) (some (0, 10, 6)) (some (0, 10, 6)) (.next
    ([-4230000000000], [9555000000000]) (some (0, 10, 6)) (some (0, 10, 6))
    fan12Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan12Owner0Part2 : FanWitness := (.next ([5430000000000], [1620000000000]) (some (8, 10, 4))
    (some (8, 10, 4)) (.next ([4695000000000], [1575000000000]) (some (8, 10, 4)) (some (8, 10, 4))
    (.next ([4500000000000], [1575000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
    ([345000000000], [135000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([4320000000000],
    [2175000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([4125000000000], [2175000000000])
    (some (8, 10, 4)) (some (8, 10, 4)) (.next ([1500000000000], [1110000000000]) (some (8, 10, 4))
    (some (8, 10, 4)) (.next ([5325000000000], [4230000000000]) (some (8, 10, 4)) (some (8, 10, 4))
    (.next ([5325000000000], [4425000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
    ([150000000000], [135000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([5190000000000],
    [4710000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([555000000000], [555000000000])
    (some (8, 10, 4)) (some (8, 10, 4)) (.next ([4575000000000], [5730000000000]) (some (8, 10, 4))
    (some (9, 10, 4)) (.next ([555000000000], [750000000000]) (some (9, 10, 4)) (some (9, 10, 4))
    (.next ([1020000000000], [1455000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next
    ([405000000000], [615000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next ([225000000000],
    [375000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next ([3465000000000], [6285000000000])
    (some (9, 10, 4)) (some (9, 10, 4)) (.next ([3270000000000], [6285000000000]) (some (9, 10, 4))
    (some (9, 10, 4)) (.next ([825000000000], [1650000000000]) (some (9, 10, 4)) (some (9, 10, 4))
    (.next ([2715000000000], [5535000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next
    ([2715000000000], [5730000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next ([1035000000000],
    [4770000000000]) (some (9, 10, 4)) (some (9, 10, 4)) (.next ([1035000000000], [4965000000000])
    (some (9, 10, 4)) (some (9, 10, 4)) fan12Owner0Part1))))))))))))))))))))))))

theorem excluded8_1 : ExcludedOn (model8.B 1 ++ [step8.q]) 9000000000000 (model8.caps 1) (model8.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3480000000000], [2640000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2610000000000, 9000000000000], [2610000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3480000000000], [5250000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([870000000000, -9000000000000], [7860000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [2610000000000, 9000000000000]) none
      none (.next ([-2640000000000, 9000000000000], [6120000000000, -9000000000000]) none none
      (.next ([-2610000000000, -9000000000000], [5220000000000, 18000000000000]) (some (3, 1, 0))
      (some (3, 1, 0)) (.next ([-5250000000000], [8730000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.next ([-7860000000000, -9000000000000], [8730000000000, 0]) (some (3, 1, 0)) (some (3, 1,
      0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_2 : ExcludedOn (model8.B 2 ++ [step8.q]) 9000000000000 (model8.caps 2) (model8.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair8_2

theorem excluded8_3 : ExcludedOn (model8.B 3 ++ [step8.q]) 9000000000000 (model8.caps 3) (model8.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair8_3

theorem excluded8_4 : ExcludedOn (model8.B 4 ++ [step8.q]) 9000000000000 (model8.caps 4) (model8.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair8_4

theorem excluded8_5 : ExcludedOn (model8.B 5 ++ [step8.q]) 9000000000000 (model8.caps 5) (model8.ord
    5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8130000000000, 9000000000000], [1140000000000,
      -9000000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([5520000000000], [3750000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([2610000000000, 9000000000000], [2610000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([2910000000000, -9000000000000],
      [3750000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0], [2610000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1140000000000, 9000000000000],
      [9270000000000, 0]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3750000000000],
      [9270000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2610000000000, -9000000000000],
      [5220000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-3750000000000,
      0], [6660000000000, -9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 3, 3)) (some (0, 3, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_6 : ExcludedOn (model8.B 6 ++ [step8.q]) 9000000000000 (model8.caps 6) (model8.ord
    6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2880000000000, 9000000000000], [870000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([3480000000000], [2640000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([2610000000000, 9000000000000],
      [6390000000000, -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([270000000000],
      [3480000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2610000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-870000000000, 9000000000000],
      [3750000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2640000000000, 9000000000000],
      [6120000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6390000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3480000000000], [3750000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_7 : ExcludedOn (model8.B 7 ++ [step8.q]) 9000000000000 (model8.caps 7) (model8.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair8_7

theorem excluded8_8 : ExcludedOn (model8.B 8 ++ [step8.q]) 9000000000000 (model8.caps 8) (model8.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair8_8

theorem excluded8_9 : ExcludedOn (model8.B 9 ++ [step8.q]) 9000000000000 (model8.caps 9) (model8.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair8_9

theorem checked8 : StepValid model8 9000000000000 step8 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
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
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints8 _)
  all_goals intro j; fin_cases j <;> decide +kernel

theorem excluded9_1 : ExcludedOn (model9.B 1 ++ [step9.q]) 9000000000000 (model9.caps 1) (model9.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3255000000000], [2265000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2610000000000, 9000000000000], [2610000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3255000000000], [4875000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([645000000000, -9000000000000], [7485000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [2610000000000, 9000000000000]) none
      none (.next ([-2265000000000, 9000000000000], [5520000000000, -9000000000000]) none none
      (.next ([-2610000000000, -9000000000000], [5220000000000, 18000000000000]) (some (3, 1, 0))
      (some (3, 1, 0)) (.next ([-4875000000000], [8130000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.next ([-7485000000000, -9000000000000], [8130000000000, 0]) (some (3, 1, 0)) (some (3, 1,
      0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_2 : ExcludedOn (model9.B 2 ++ [step9.q]) 9000000000000 (model9.caps 2) (model9.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair9_2

theorem excluded9_3 : ExcludedOn (model9.B 3 ++ [step9.q]) 9000000000000 (model9.caps 3) (model9.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair9_3

theorem excluded9_4 : ExcludedOn (model9.B 4 ++ [step9.q]) 9000000000000 (model9.caps 4) (model9.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair9_4

theorem excluded9_5 : ExcludedOn (model9.B 5 ++ [step9.q]) 9000000000000 (model9.caps 5) (model9.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair9_5

theorem excluded9_6 : ExcludedOn (model9.B 6 ++ [step9.q]) 9000000000000 (model9.caps 6) (model9.ord
    6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3480000000000, 9000000000000], [645000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([3255000000000], [2265000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([2610000000000, 9000000000000],
      [6390000000000, -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([870000000000],
      [3255000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2610000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-645000000000, 9000000000000],
      [4125000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2265000000000, 9000000000000],
      [5520000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6390000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3255000000000], [4125000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_7 : ExcludedOn (model9.B 7 ++ [step9.q]) 9000000000000 (model9.caps 7) (model9.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair9_7

theorem excluded9_8 : ExcludedOn (model9.B 8 ++ [step9.q]) 9000000000000 (model9.caps 8) (model9.ord
    8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair9_8

theorem excluded9_9 : ExcludedOn (model9.B 9 ++ [step9.q]) 9000000000000 (model9.caps 9) (model9.ord
    9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair9_9

theorem checked9 : StepValid model9 9000000000000 step9 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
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
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints9 _)
  all_goals intro j; fin_cases j <;> decide +kernel

theorem excluded10_0 : ExcludedOn (model10.B 0 ++ [step10.q]) 9000000000000 (model10.caps 0)
    (model10.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_0

theorem excluded10_1 : ExcludedOn (model10.B 1 ++ [step10.q]) 9000000000000 (model10.caps 1)
    (model10.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_1

theorem excluded10_2 : ExcludedOn (model10.B 2 ++ [step10.q]) 9000000000000 (model10.caps 2)
    (model10.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_2

theorem excluded10_3 : ExcludedOn (model10.B 3 ++ [step10.q]) 9000000000000 (model10.caps 3)
    (model10.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_3

theorem excluded10_4 : ExcludedOn (model10.B 4 ++ [step10.q]) 9000000000000 (model10.caps 4)
    (model10.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_4

theorem excluded10_5 : ExcludedOn (model10.B 5 ++ [step10.q]) 9000000000000 (model10.caps 5)
    (model10.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_5

theorem excluded10_6 : ExcludedOn (model10.B 6 ++ [step10.q]) 9000000000000 (model10.caps 6)
    (model10.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1710000000000, 0], [900000000000,
      9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2610000000000, 9000000000000],
      [6390000000000, -9000000000000]) (some (2, 0, 2)) (some (2, 3, 2)) (.next ([0, 0],
      [2610000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-900000000000,
      -9000000000000], [2610000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-6390000000000, 9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (0, 3, 2))
      (.terminal (some (0, 3, 2)) (some (0, 1, 2)) (some (0, 3, 2))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_7 : ExcludedOn (model10.B 7 ++ [step10.q]) 9000000000000 (model10.caps 7)
    (model10.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_7

theorem excluded10_8 : ExcludedOn (model10.B 8 ++ [step10.q]) 9000000000000 (model10.caps 8)
    (model10.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair10_8

theorem checked10 : StepValid model10 9000000000000 step10 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
    · exact excluded10_0
    · exact excluded10_1
    · exact excluded10_2
    · exact excluded10_3
    · exact excluded10_4
    · exact excluded10_5
    · exact excluded10_6
    · exact excluded10_7
    · exact excluded10_8
    · exact (hj rfl).elim
theorem next10 : model10.insert step10 = model11 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints10 _)
  all_goals intro j; fin_cases j <;> decide +kernel

theorem excluded11_0 : ExcludedOn (model11.B 0 ++ [step11.q]) 9000000000000 (model11.caps 0)
    (model11.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7845000000000], [270000000000]) (some (10, 1,
      4)) (some (10, 2, 4)) (.next ([6180000000000], [315000000000]) (some (10, 2, 4)) (some (10, 2,
      4)) (.next ([1575000000000], [150000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
      ([1860000000000], [195000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([7470000000000],
      [870000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([6000000000000], [825000000000])
      (some (10, 2, 4)) (some (10, 2, 4)) (.next ([5805000000000], [1020000000000]) (some (10, 2,
      4)) (some (10, 2, 4)) fan11Owner0Part2)))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded11_1 : ExcludedOn (model11.B 1 ++ [step11.q]) 9000000000000 (model11.caps 1)
    (model11.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair11_1

theorem excluded11_2 : ExcludedOn (model11.B 2 ++ [step11.q]) 9000000000000 (model11.caps 2)
    (model11.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6390000000000, -9000000000000], [15000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([5205000000000, 9000000000000],
      [3795000000000, -9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2610000000000,
      9000000000000], [2610000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([2595000000000], [6405000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0, 0],
      [2610000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-15000000000,
      -9000000000000], [6405000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([-3795000000000,
      9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-2610000000000,
      -9000000000000], [5220000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-6405000000000], [9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded11_4 : ExcludedOn (model11.B 4 ++ [step11.q]) 9000000000000 (model11.caps 4)
    (model11.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6405000000000], [2595000000000]) (some (2, 0,
      3)) (some (2, 1, 3)) (.next ([2610000000000, 9000000000000], [2610000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([3795000000000, -9000000000000], [5205000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([15000000000, 9000000000000],
      [6390000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [2610000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-2595000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2610000000000, -9000000000000],
      [5220000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-5205000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6390000000000, 9000000000000], [6405000000000]) (some (0, 1, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded11_5 : ExcludedOn (model11.B 5 ++ [step11.q]) 9000000000000 (model11.caps 5)
    (model11.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair11_5

theorem excluded11_6 : ExcludedOn (model11.B 6 ++ [step11.q]) 9000000000000 (model11.caps 6)
    (model11.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair11_6

theorem excluded11_7 : ExcludedOn (model11.B 7 ++ [step11.q]) 9000000000000 (model11.caps 7)
    (model11.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair11_7

theorem excluded11_8 : ExcludedOn (model11.B 8 ++ [step11.q]) 9000000000000 (model11.caps 8)
    (model11.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair11_8

theorem excluded11_9 : ExcludedOn (model11.B 9 ++ [step11.q]) 9000000000000 (model11.caps 9)
    (model11.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair11_9

theorem checked11 : StepValid model11 9000000000000 step11 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
    · exact excluded11_0
    · exact excluded11_1
    · exact excluded11_2
    · exact (hj rfl).elim
    · exact excluded11_4
    · exact excluded11_5
    · exact excluded11_6
    · exact excluded11_7
    · exact excluded11_8
    · exact excluded11_9
theorem next11 : model11.insert step11 = model12 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints11 _)
  all_goals intro j; fin_cases j <;> decide +kernel

theorem excluded12_0 : ExcludedOn (model12.B 0 ++ [step12.q]) 9000000000000 (model12.caps 0)
    (model12.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6180000000000], [315000000000]) (some (8, 10,
      4)) (some (8, 10, 4)) (.next ([1575000000000], [150000000000]) (some (8, 10, 4)) (some (8, 10,
      4)) (.next ([1860000000000], [195000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
      ([6000000000000], [825000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([5805000000000],
      [1020000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([1575000000000], [345000000000])
      (some (8, 10, 4)) (some (8, 10, 4)) (.next ([5625000000000], [1425000000000]) (some (8, 10,
      4)) (some (8, 10, 4)) fan12Owner0Part2)))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded12_1 : ExcludedOn (model12.B 1 ++ [step12.q]) 9000000000000 (model12.caps 1)
    (model12.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair12_1

theorem excluded12_2 : ExcludedOn (model12.B 2 ++ [step12.q]) 9000000000000 (model12.caps 2)
    (model12.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair12_2

theorem excluded12_3 : ExcludedOn (model12.B 3 ++ [step12.q]) 9000000000000 (model12.caps 3)
    (model12.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair12_3

theorem excluded12_4 : ExcludedOn (model12.B 4 ++ [step12.q]) 9000000000000 (model12.caps 4)
    (model12.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair12_4

theorem excluded12_6 : ExcludedOn (model12.B 6 ++ [step12.q]) 9000000000000 (model12.caps 6)
    (model12.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair12_6

theorem excluded12_7 : ExcludedOn (model12.B 7 ++ [step12.q]) 9000000000000 (model12.caps 7)
    (model12.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair12_7

theorem excluded12_8 : ExcludedOn (model12.B 8 ++ [step12.q]) 9000000000000 (model12.caps 8)
    (model12.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair12_8

theorem excluded12_9 : ExcludedOn (model12.B 9 ++ [step12.q]) 9000000000000 (model12.caps 9)
    (model12.ord 9) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4980000000000, 0], [1410000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 1, 2)) (.next ([4980000000000], [4020000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1710000000000], [2310000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([2610000000000, 9000000000000], [4680000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0], [2610000000000, 9000000000000]) (some (3, 1,
      2)) (some (3, 1, 2)) (.next ([-1410000000000, 9000000000000], [6390000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-4020000000000], [9000000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([-2310000000000], [4020000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-4680000000000, 9000000000000], [7290000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3))
      (.terminal (some (0, 1, 3)) (some (0, 1, 3)) (some (0, 1, 3))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem checked12 : StepValid model12 9000000000000 step12 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
    · exact excluded12_0
    · exact excluded12_1
    · exact excluded12_2
    · exact excluded12_3
    · exact excluded12_4
    · exact (hj rfl).elim
    · exact excluded12_6
    · exact excluded12_7
    · exact excluded12_8
    · exact excluded12_9
theorem next12 : model12.insert step12 = model13 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints12 _)
  all_goals intro j; fin_cases j <;> decide +kernel

theorem excluded13_0 : ExcludedOn (model13.B 0 ++ [step13.q]) 9000000000000 (model13.caps 0)
    (model13.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_0

theorem excluded13_1 : ExcludedOn (model13.B 1 ++ [step13.q]) 9000000000000 (model13.caps 1)
    (model13.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_1

theorem excluded13_2 : ExcludedOn (model13.B 2 ++ [step13.q]) 9000000000000 (model13.caps 2)
    (model13.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_2

theorem excluded13_3 : ExcludedOn (model13.B 3 ++ [step13.q]) 9000000000000 (model13.caps 3)
    (model13.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2610000000000, 9000000000000], [915000000000,
      -9000000000000]) (some (2, 4, 1)) (some (4, 4, 1)) (.next ([6405000000000], [3525000000000])
      (some (4, 0, 1)) (some (4, 0, 1)) (.next ([3795000000000, -9000000000000], [2610000000000,
      9000000000000]) (some (4, 0, 1)) (some (4, 0, 1)) (.next ([2610000000000, 9000000000000],
      [2610000000000, 9000000000000]) (some (4, 0, 1)) (some (4, 1, 1)) (.next ([2610000000000,
      9000000000000], [3795000000000, -9000000000000]) (some (4, 1, 1)) (some (4, 1, 1)) (.next
      ([0], [2610000000000, 9000000000000]) (some (4, 1, 1)) (some (4, 1, 2)) (.next
      ([-915000000000, 9000000000000], [3525000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-3525000000000], [9930000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-2610000000000,
      -9000000000000], [6405000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-2610000000000,
      -9000000000000], [5220000000000, 18000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-3795000000000, 9000000000000], [6405000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded13_4 : ExcludedOn (model13.B 4 ++ [step13.q]) 9000000000000 (model13.caps 4)
    (model13.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_4

theorem excluded13_5 : ExcludedOn (model13.B 5 ++ [step13.q]) 9000000000000 (model13.caps 5)
    (model13.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_5

theorem excluded13_6 : ExcludedOn (model13.B 6 ++ [step13.q]) 9000000000000 (model13.caps 6)
    (model13.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_6

theorem excluded13_7 : ExcludedOn (model13.B 7 ++ [step13.q]) 9000000000000 (model13.caps 7)
    (model13.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_7

theorem excluded13_9 : ExcludedOn (model13.B 9 ++ [step13.q]) 9000000000000 (model13.caps 9)
    (model13.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair13_9

theorem checked13 : StepValid model13 9000000000000 step13 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
    · exact excluded13_0
    · exact excluded13_1
    · exact excluded13_2
    · exact excluded13_3
    · exact excluded13_4
    · exact excluded13_5
    · exact excluded13_6
    · exact excluded13_7
    · exact (hj rfl).elim
    · exact excluded13_9
theorem next13 : model13.insert step13 = model14 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints13 _)
  all_goals intro j; fin_cases j <;> decide +kernel

theorem excluded14_0 : ExcludedOn (model14.B 0 ++ [step14.q]) 9000000000000 (model14.caps 0)
    (model14.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_0

theorem excluded14_1 : ExcludedOn (model14.B 1 ++ [step14.q]) 9000000000000 (model14.caps 1)
    (model14.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_1

theorem excluded14_2 : ExcludedOn (model14.B 2 ++ [step14.q]) 9000000000000 (model14.caps 2)
    (model14.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_2

theorem excluded14_3 : ExcludedOn (model14.B 3 ++ [step14.q]) 9000000000000 (model14.caps 3)
    (model14.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3405000000000], [75000000000]) (some (2, 4, 1))
      (some (3, 4, 1)) (.next ([6090000000000, 9000000000000], [390000000000, -9000000000000]) (some
      (3, 4, 1)) (some (3, 4, 1)) (.next ([3795000000000, -9000000000000], [2610000000000,
      9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([3480000000000], [3000000000000])
      (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2610000000000, 9000000000000], [2610000000000,
      9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([2610000000000, 9000000000000],
      [3795000000000, -9000000000000]) (some (3, 4, 1)) (some (3, 4, 1)) (.next ([870000000000,
      -9000000000000], [3000000000000]) (some (3, 4, 1)) (some (3, 4, 2)) (.next ([0],
      [2610000000000, 9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-75000000000],
      [3480000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-390000000000, 9000000000000],
      [6480000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2610000000000, -9000000000000],
      [6405000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3000000000000], [6480000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2610000000000, -9000000000000], [5220000000000,
      18000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3795000000000, 9000000000000],
      [6405000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3000000000000], [3870000000000,
      -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (4, 1,
      2)) (some (4, 1, 2))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel)
      0 1 100 (by decide +kernel)
  certify_fan

theorem excluded14_5 : ExcludedOn (model14.B 5 ++ [step14.q]) 9000000000000 (model14.caps 5)
    (model14.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_5

theorem excluded14_6 : ExcludedOn (model14.B 6 ++ [step14.q]) 9000000000000 (model14.caps 6)
    (model14.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_6

theorem excluded14_7 : ExcludedOn (model14.B 7 ++ [step14.q]) 9000000000000 (model14.caps 7)
    (model14.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_7

theorem excluded14_8 : ExcludedOn (model14.B 8 ++ [step14.q]) 9000000000000 (model14.caps 8)
    (model14.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_8

theorem excluded14_9 : ExcludedOn (model14.B 9 ++ [step14.q]) 9000000000000 (model14.caps 9)
    (model14.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair14_9

theorem checked14 : StepValid model14 9000000000000 step14 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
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
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints14 _)
  all_goals intro j; fin_cases j <;> decide +kernel

theorem excluded15_0 : ExcludedOn (model15.B 0 ++ [step15.q]) 9000000000000 (model15.caps 0)
    (model15.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_0

theorem excluded15_1 : ExcludedOn (model15.B 1 ++ [step15.q]) 9000000000000 (model15.caps 1)
    (model15.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_1

theorem excluded15_2 : ExcludedOn (model15.B 2 ++ [step15.q]) 9000000000000 (model15.caps 2)
    (model15.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_2

theorem excluded15_3 : ExcludedOn (model15.B 3 ++ [step15.q]) 9000000000000 (model15.caps 3)
    (model15.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_3

theorem excluded15_5 : ExcludedOn (model15.B 5 ++ [step15.q]) 9000000000000 (model15.caps 5)
    (model15.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_5

theorem excluded15_6 : ExcludedOn (model15.B 6 ++ [step15.q]) 9000000000000 (model15.caps 6)
    (model15.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_6

theorem excluded15_7 : ExcludedOn (model15.B 7 ++ [step15.q]) 9000000000000 (model15.caps 7)
    (model15.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_7

theorem excluded15_8 : ExcludedOn (model15.B 8 ++ [step15.q]) 9000000000000 (model15.caps 8)
    (model15.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_8

theorem excluded15_9 : ExcludedOn (model15.B 9 ++ [step15.q]) 9000000000000 (model15.caps 9)
    (model15.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair15_9

theorem checked15 : StepValid model15 9000000000000 step15 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    fin_cases j
    · exact excluded15_0
    · exact excluded15_1
    · exact excluded15_2
    · exact excluded15_3
    · exact (hj rfl).elim
    · exact excluded15_5
    · exact excluded15_6
    · exact excluded15_7
    · exact excluded15_8
    · exact excluded15_9
theorem next15 : model15.insert step15 = model16 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints15 _)
  all_goals intro j; fin_cases j <;> decide +kernel

end Sext290000300000
end ConwaySoifer.Simplified.Certificates
