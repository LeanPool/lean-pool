/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs
import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint220000230000

/-!
# Sint 220000 230000 1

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sint220000230000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sint220000230000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan10Owner0Part0 : FanWitness := (.next ([0], [81000000000]) (some (7, 2, 5)) (some (7, 2, 5))
    (.next ([-225000000000], [6705000000000]) (some (7, 2, 5)) (some (7, 3, 5)) (.next
    ([-306000000000], [6705000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-81000000000],
    [1620000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-420000000000], [6165000000000])
    (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-162000000000], [1701000000000]) (some (7, 3, 5))
    (some (7, 3, 5)) (.next ([-765000000000], [6165000000000]) (some (7, 3, 5)) (some (7, 3, 5))
    (.next ([-4725000000000], [10335000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next
    ([-4725000000000], [9990000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-540000000000],
    [1080000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-1161000000000], [2160000000000])
    (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-540000000000], [999000000000]) (some (7, 3, 5))
    (some (7, 3, 5)) (.next ([-621000000000], [1080000000000]) (some (7, 3, 5)) (some (7, 4, 5))
    (.next ([-3510000000000], [5490000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next
    ([-3591000000000], [5571000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-2970000000000],
    [4491000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-5166000000000], [6906000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-4590000000000], [6030000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-5166000000000], [6561000000000]) (some (7, 4, 5)) (some (7, 4, 5))
    (.next ([-6246000000000], [7365000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next
    ([-3429000000000], [3870000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-6246000000000],
    [7020000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-6705000000000], [6825000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-6705000000000], [6744000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.terminal (some (7, 4, 5)) (some (7, 4, 5)) (some (7, 4,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part0 : FanWitness := (.next ([0], [81000000000]) (some (7, 2, 5)) (some (7, 2, 5))
    (.next ([-9000000000], [3429000000000]) (some (7, 2, 5)) (some (7, 3, 5)) (.next
    ([-225000000000], [6705000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-306000000000],
    [6705000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-81000000000], [1620000000000])
    (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-420000000000], [6165000000000]) (some (7, 3, 5))
    (some (7, 3, 5)) (.next ([-162000000000], [1701000000000]) (some (7, 3, 5)) (some (7, 3, 5))
    (.next ([-765000000000], [6165000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next
    ([-540000000000], [1080000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-5175000000000],
    [10335000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-5175000000000], [9990000000000])
    (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-1161000000000], [2160000000000]) (some (7, 3, 5))
    (some (7, 3, 5)) (.next ([-540000000000], [999000000000]) (some (7, 3, 5)) (some (7, 3, 5))
    (.next ([-621000000000], [1080000000000]) (some (7, 3, 5)) (some (7, 4, 5)) (.next
    ([-3510000000000], [5040000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-3591000000000],
    [5121000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-2970000000000], [4041000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-5166000000000], [6906000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-5166000000000], [6561000000000]) (some (7, 4, 5)) (some (7, 4, 5))
    (.next ([-4590000000000], [5580000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next
    ([-6246000000000], [7365000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-6246000000000],
    [7020000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-6705000000000], [6825000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-6705000000000], [6744000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.terminal (some (7, 4, 5)) (some (7, 4, 5)) (some (7, 4,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan12Owner0Part0 : FanWitness := (.next ([0], [81000000000]) (some (7, 2, 5)) (some (7, 2, 5))
    (.next ([-225000000000], [6705000000000]) (some (7, 2, 5)) (some (7, 3, 5)) (.next
    ([-306000000000], [6705000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-81000000000],
    [1620000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-420000000000], [6165000000000])
    (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-162000000000], [1701000000000]) (some (7, 3, 5))
    (some (7, 3, 5)) (.next ([-765000000000], [6165000000000]) (some (7, 3, 5)) (some (7, 3, 5))
    (.next ([-879000000000], [3879000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next
    ([-1224000000000], [4224000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-2484000000000],
    [8166000000000]) (some (7, 3, 5)) (some (7, 3, 7)) (.next ([-3105000000000], [9246000000000])
    (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-4104000000000], [9705000000000]) (some (0, 3, 7))
    (some (0, 3, 7)) (.next ([-4185000000000], [9705000000000]) (some (0, 3, 7)) (some (0, 3, 7))
    (.next ([-540000000000], [1080000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next
    ([-4644000000000], [9165000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-1161000000000],
    [2160000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-540000000000], [999000000000])
    (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-621000000000], [1080000000000]) (some (0, 3, 7))
    (some (0, 4, 7)) (.next ([-5166000000000], [6906000000000]) (some (0, 4, 7)) (some (1, 4, 7))
    (.next ([-5166000000000], [6561000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next
    ([-6246000000000], [7365000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-6246000000000],
    [7020000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-6705000000000], [6825000000000])
    (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-6705000000000], [6744000000000]) (some (1, 4, 7))
    (some (1, 4, 7)) (.terminal (some (1, 4, 7)) (some (1, 4, 7)) (some (1, 4,
    7)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan13Owner4Part0 : FanWitness := (.next ([4365000000000], [4950000000000]) (some (6, 1, 2))
    (some (6, 1, 2)) (.next ([3915000000000], [4950000000000]) (some (6, 1, 2)) (some (6, 1, 2))
    (.next ([2070000000000, -9000000000000], [2880000000000, 9000000000000]) (some (6, 1, 2)) (some
    (6, 1, 2)) (.next ([1530000000000, 9000000000000], [2970000000000, -9000000000000]) (some (6, 1,
    2)) (some (6, 1, 2)) (.next ([750000000000], [1584000000000, -9000000000000]) (some (6, 1, 2))
    (some (6, 1, 2)) (.next ([1080000000000, 9000000000000], [2970000000000, -9000000000000]) (some
    (6, 1, 2)) (some (6, 1, 2)) (.next ([1251000000000], [4314000000000]) (some (6, 1, 2)) (some (6,
    1, 2)) (.next ([750000000000], [3564000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([0,
    0], [1980000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([-450000000000],
    [4950000000000]) (some (6, 1, 2)) (some (6, 1, 3)) (.next ([-636000000000], [3750000000000])
    (some (6, 1, 3)) (some (6, 1, 3)) (.next ([-900000000000], [4950000000000]) (some (6, 1, 3))
    (some (6, 1, 3)) (.next ([-636000000000], [3300000000000]) (some (6, 1, 3)) (some (6, 1, 3))
    (.next ([-1230000000000, -9000000000000], [5544000000000, 9000000000000]) (some (6, 1, 3)) (some
    (6, 1, 4)) (.next ([-1980000000000, -9000000000000], [4815000000000]) (some (6, 1, 4)) (some (6,
    1, 4)) (.next ([-2430000000000, -9000000000000], [4950000000000, 0]) (some (6, 1, 4)) (some (6,
    1, 4)) (.next ([-4950000000000], [9315000000000]) (some (6, 1, 4)) (some (6, 2, 4)) (.next
    ([-4950000000000], [8865000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([-2880000000000,
    -9000000000000], [4950000000000, 0]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([-2970000000000,
    9000000000000], [4500000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([-1584000000000,
    9000000000000], [2334000000000, -9000000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next
    ([-2970000000000, 9000000000000], [4050000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next
    ([-4314000000000], [5565000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([-3564000000000],
    [4314000000000]) (some (6, 2, 4)) (some (6, 2, 6)) (.terminal (some (6, 2, 6)) (some (0, 2, 6))
    (some (6, 2, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan14Owner4Part0 : FanWitness := (.next ([4314000000000, 0], [1230000000000, 9000000000000])
    (some (4, 6, 2)) (some (4, 6, 2)) (.next ([2520000000000, -9000000000000], [2430000000000,
    9000000000000]) (some (4, 6, 2)) (some (4, 6, 2)) (.next ([4314000000000], [4770000000000])
    (some (4, 6, 2)) (some (4, 6, 2)) (.next ([2070000000000, -9000000000000], [2880000000000,
    9000000000000]) (some (4, 6, 2)) (some (4, 6, 2)) (.next ([1530000000000, 9000000000000],
    [2970000000000, -9000000000000]) (some (4, 6, 2)) (some (4, 6, 2)) (.next ([750000000000],
    [1584000000000, -9000000000000]) (some (4, 6, 2)) (some (4, 6, 2)) (.next ([1080000000000,
    9000000000000], [2970000000000, -9000000000000]) (some (4, 6, 2)) (some (5, 6, 2)) (.next
    ([1980000000000, 9000000000000], [5520000000000]) (some (5, 6, 2)) (some (5, 6, 2)) (.next
    ([750000000000], [3564000000000]) (some (5, 6, 2)) (some (5, 6, 2)) (.next ([0, 0],
    [1980000000000, 9000000000000]) (some (5, 6, 2)) (some (5, 6, 2)) (.next ([-450000000000],
    [4950000000000]) (some (0, 6, 2)) (some (0, 6, 3)) (.next ([-636000000000], [3750000000000])
    (some (0, 6, 3)) (some (0, 6, 3)) (.next ([-1020000000000], [5970000000000]) (some (0, 6, 3))
    (some (0, 6, 3)) (.next ([-900000000000], [4950000000000]) (some (0, 6, 3)) (some (0, 6, 3))
    (.next ([-636000000000], [3300000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next
    ([-1230000000000, -9000000000000], [5544000000000, 9000000000000]) (some (0, 6, 3)) (some (0, 6,
    4)) (.next ([-2430000000000, -9000000000000], [4950000000000, 0]) (some (0, 6, 4)) (some (0, 6,
    4)) (.next ([-4770000000000], [9084000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-2880000000000, -9000000000000], [4950000000000, 0]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-2970000000000, 9000000000000], [4500000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-1584000000000, 9000000000000], [2334000000000, -9000000000000]) (some (0, 6, 4)) (some (0, 6,
    4)) (.next ([-2970000000000, 9000000000000], [4050000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-5520000000000], [7500000000000, 9000000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-3564000000000], [4314000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.terminal (some
    (0, 6, 4)) (some (0, 6, 4)) (some (0, 6, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan15Owner4Part0 : FanWitness := (.next ([1530000000000, 9000000000000], [2970000000000,
    -9000000000000]) (some (4, 6, 6)) (some (4, 6, 6)) (.next ([750000000000], [1584000000000,
    -9000000000000]) (some (4, 6, 6)) (some (4, 6, 6)) (.next ([1080000000000, 9000000000000],
    [2970000000000, -9000000000000]) (some (4, 6, 6)) (some (5, 6, 6)) (.next ([1275000000000],
    [4125000000000]) (some (5, 6, 6)) (some (5, 6, 6)) (.next ([1275000000000], [4575000000000])
    (some (5, 6, 2)) (some (5, 6, 2)) (.next ([750000000000], [3564000000000]) (some (5, 6, 2))
    (some (5, 6, 2)) (.next ([639000000000], [7875000000000]) (some (5, 6, 2)) (some (5, 6, 2))
    (.next ([0, 0], [1980000000000, 9000000000000]) (some (5, 6, 2)) (some (5, 6, 2)) (.next
    ([-450000000000], [4950000000000]) (some (0, 6, 2)) (some (0, 6, 3)) (.next ([-636000000000],
    [3750000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([-900000000000], [4950000000000])
    (some (0, 6, 3)) (some (0, 6, 3)) (.next ([-1695000000000, 9000000000000], [8625000000000])
    (some (0, 6, 3)) (some (0, 6, 3)) (.next ([-1230000000000, -9000000000000], [5544000000000,
    9000000000000]) (some (0, 6, 3)) (some (0, 6, 4)) (.next ([-3675000000000], [8625000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2430000000000, -9000000000000], [4950000000000, 0])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-3675000000000, 0], [6645000000000, -9000000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2880000000000, -9000000000000], [4950000000000, 0])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2970000000000, 9000000000000], [4500000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-1584000000000, 9000000000000], [2334000000000,
    -9000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2970000000000, 9000000000000],
    [4050000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-4125000000000], [5400000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-4575000000000], [5850000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-3564000000000], [4314000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-7875000000000], [8514000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.terminal (some
    (0, 6, 4)) (some (0, 6, 4)) (some (0, 6, 4)))))))))))))))))))))))))))

theorem excluded8_0 : ExcludedOn (model8.B 0 ++ [step8.q]) 9000000000000 (model8.caps 0) (model8.ord
    0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_1 : ExcludedOn (model8.B 1 ++ [step8.q]) 9000000000000 (model8.caps 1) (model8.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_2 : ExcludedOn (model8.B 2 ++ [step8.q]) 9000000000000 (model8.caps 2) (model8.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_3 : ExcludedOn (model8.B 3 ++ [step8.q]) 9000000000000 (model8.caps 3) (model8.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_4 : ExcludedOn (model8.B 4 ++ [step8.q]) 9000000000000 (model8.caps 4) (model8.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded8_0
    · exact excluded8_1
    · exact excluded8_2
    · exact excluded8_3
    · exact excluded8_4
    · exact excluded8_5
    · exact excluded8_6
    · exact excluded8_7
    · exact (hj rfl).elim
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

theorem excluded9_0 : ExcludedOn (model9.B 0 ++ [step9.q]) 9000000000000 (model9.caps 0) (model9.ord
    0) 0 1 100 := by
  refine exclude_checkpoint (.pair 5 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_1 : ExcludedOn (model9.B 1 ++ [step9.q]) 9000000000000 (model9.caps 1) (model9.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_2 : ExcludedOn (model9.B 2 ++ [step9.q]) 9000000000000 (model9.caps 2) (model9.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_3 : ExcludedOn (model9.B 3 ++ [step9.q]) 9000000000000 (model9.caps 3) (model9.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_8 : ExcludedOn (model9.B 8 ++ [step9.q]) 9000000000000 (model9.caps 8) (model9.ord
    8) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3705000000000, -9000000000000], [1980000000000,
      9000000000000]) (some (0, 0, 3)) (some (0, 1, 3)) (.next ([5436000000000], [4314000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([3456000000000, -9000000000000], [4314000000000, 0])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([1371000000000], [4065000000000]) (some (0, 1, 3))
      (some (0, 3, 3)) (.next ([0, 0], [1980000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3,
      2)) (.next ([-1980000000000, -9000000000000], [5685000000000, 0]) (some (0, 3, 2)) (some (0,
      3, 2)) (.next ([-4314000000000], [9750000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-4314000000000, 0], [7770000000000, -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-4065000000000], [5436000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded9_0
    · exact excluded9_1
    · exact excluded9_2
    · exact excluded9_3
    · exact (hj rfl).elim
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

theorem excluded10_0 : ExcludedOn (model10.B 0 ++ [step10.q]) 9000000000000 (model10.caps 0)
    (model10.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6480000000000], [225000000000]) (some (5, 7, 4))
      (some (6, 7, 4)) (.next ([6399000000000], [306000000000]) (some (6, 7, 4)) (some (6, 7, 4))
      (.next ([1539000000000], [81000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next
      ([5745000000000], [420000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next ([1539000000000],
      [162000000000]) (some (6, 7, 4)) (some (6, 7, 5)) (.next ([5400000000000], [765000000000])
      (some (6, 7, 5)) (some (6, 7, 5)) (.next ([5610000000000], [4725000000000]) (some (6, 7, 5))
      (some (6, 7, 5)) (.next ([5265000000000], [4725000000000]) (some (6, 7, 5)) (some (6, 7, 5))
      (.next ([540000000000], [540000000000]) (some (6, 7, 5)) (some (7, 7, 5)) (.next
      ([999000000000], [1161000000000]) (some (7, 7, 5)) (some (7, 7, 5)) (.next ([459000000000],
      [540000000000]) (some (7, 7, 5)) (some (7, 7, 5)) (.next ([459000000000], [621000000000])
      (some (7, 7, 5)) (some (7, 7, 5)) (.next ([1980000000000], [3510000000000]) (some (7, 7, 5))
      (some (7, 7, 5)) (.next ([1980000000000], [3591000000000]) (some (7, 2, 5)) (some (7, 2, 5))
      (.next ([1521000000000], [2970000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next
      ([1740000000000], [5166000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([1440000000000],
      [4590000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([1395000000000], [5166000000000])
      (some (7, 2, 5)) (some (7, 2, 5)) (.next ([1119000000000], [6246000000000]) (some (7, 2, 5))
      (some (7, 2, 5)) (.next ([441000000000], [3429000000000]) (some (7, 2, 5)) (some (7, 2, 5))
      (.next ([774000000000], [6246000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next
      ([120000000000], [6705000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([39000000000],
      [6705000000000]) (some (7, 2, 5)) (some (7, 2, 5)) fan10Owner0Part0))))))))))))))))))))))))
      (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_1 : ExcludedOn (model10.B 1 ++ [step10.q]) 9000000000000 (model10.caps 1)
    (model10.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_2 : ExcludedOn (model10.B 2 ++ [step10.q]) 9000000000000 (model10.caps 2)
    (model10.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_3 : ExcludedOn (model10.B 3 ++ [step10.q]) 9000000000000 (model10.caps 3)
    (model10.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_5 : ExcludedOn (model10.B 5 ++ [step10.q]) 9000000000000 (model10.caps 5)
    (model10.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4950000000000, 0], [2970000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([1980000000000, 9000000000000],
      [1980000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2970000000000,
      -9000000000000], [6930000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0,
      0], [1980000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-2970000000000,
      9000000000000], [7920000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 2, 3)) (.next
      ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (0, 2, 3)) (some (0,
      2, 3)) (.next ([-6930000000000, -9000000000000], [9900000000000]) (some (0, 2, 3)) (some (0,
      2, 3)) (.terminal (some (0, 2, 3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_6 : ExcludedOn (model10.B 6 ++ [step10.q]) 9000000000000 (model10.caps 6)
    (model10.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_7 : ExcludedOn (model10.B 7 ++ [step10.q]) 9000000000000 (model10.caps 7)
    (model10.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded10_0
    · exact excluded10_1
    · exact excluded10_2
    · exact excluded10_3
    · exact (hj rfl).elim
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

theorem excluded11_0 : ExcludedOn (model11.B 0 ++ [step11.q]) 9000000000000 (model11.caps 0)
    (model11.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3420000000000], [9000000000]) (some (5, 7, 4))
      (some (6, 7, 4)) (.next ([6480000000000], [225000000000]) (some (6, 7, 4)) (some (6, 7, 4))
      (.next ([6399000000000], [306000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next
      ([1539000000000], [81000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next ([5745000000000],
      [420000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next ([1539000000000], [162000000000])
      (some (6, 7, 4)) (some (6, 7, 5)) (.next ([5400000000000], [765000000000]) (some (6, 7, 5))
      (some (6, 7, 5)) (.next ([540000000000], [540000000000]) (some (6, 7, 5)) (some (6, 7, 5))
      (.next ([5160000000000], [5175000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next
      ([4815000000000], [5175000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([999000000000],
      [1161000000000]) (some (6, 7, 5)) (some (7, 7, 5)) (.next ([459000000000], [540000000000])
      (some (7, 7, 5)) (some (7, 7, 5)) (.next ([459000000000], [621000000000]) (some (7, 7, 5))
      (some (7, 7, 5)) (.next ([1530000000000], [3510000000000]) (some (7, 7, 5)) (some (7, 7, 5))
      (.next ([1530000000000], [3591000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next
      ([1071000000000], [2970000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([1740000000000],
      [5166000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([1395000000000], [5166000000000])
      (some (7, 2, 5)) (some (7, 2, 5)) (.next ([990000000000], [4590000000000]) (some (7, 2, 5))
      (some (7, 2, 5)) (.next ([1119000000000], [6246000000000]) (some (7, 2, 5)) (some (7, 2, 5))
      (.next ([774000000000], [6246000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next
      ([120000000000], [6705000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([39000000000],
      [6705000000000]) (some (7, 2, 5)) (some (7, 2, 5)) fan11Owner0Part0))))))))))))))))))))))))
      (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded11_1 : ExcludedOn (model11.B 1 ++ [step11.q]) 9000000000000 (model11.caps 1)
    (model11.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_2 : ExcludedOn (model11.B 2 ++ [step11.q]) 9000000000000 (model11.caps 2)
    (model11.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_3 : ExcludedOn (model11.B 3 ++ [step11.q]) 9000000000000 (model11.caps 3)
    (model11.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_5 : ExcludedOn (model11.B 5 ++ [step11.q]) 9000000000000 (model11.caps 5)
    (model11.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4950000000000, 0], [2520000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([4950000000000], [4500000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1980000000000, 9000000000000], [1980000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([2970000000000, -9000000000000],
      [6480000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-2520000000000,
      9000000000000], [7470000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 2, 3)) (.next
      ([-4500000000000], [9450000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-1980000000000,
      -9000000000000], [3960000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-6480000000000, -9000000000000], [9450000000000]) (some (0, 2, 3)) (some (0, 2, 3))
      (.terminal (some (0, 2, 3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded11_6 : ExcludedOn (model11.B 6 ++ [step11.q]) 9000000000000 (model11.caps 6)
    (model11.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_7 : ExcludedOn (model11.B 7 ++ [step11.q]) 9000000000000 (model11.caps 7)
    (model11.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded11_0
    · exact excluded11_1
    · exact excluded11_2
    · exact excluded11_3
    · exact (hj rfl).elim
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
  apply ExclusionHint.sound (.witnessedFan (.next ([6480000000000], [225000000000]) (some (7, 1, 4))
      (some (7, 1, 4)) (.next ([6399000000000], [306000000000]) (some (7, 1, 4)) (some (7, 1, 4))
      (.next ([1539000000000], [81000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([5745000000000], [420000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([1539000000000],
      [162000000000]) (some (7, 1, 4)) (some (7, 1, 5)) (.next ([5400000000000], [765000000000])
      (some (7, 1, 5)) (some (7, 1, 5)) (.next ([3000000000000], [879000000000]) (some (7, 1, 5))
      (some (7, 1, 5)) (.next ([3000000000000], [1224000000000]) (some (7, 1, 5)) (some (7, 1, 5))
      (.next ([5682000000000], [2484000000000]) (some (7, 1, 5)) (some (7, 1, 5)) (.next
      ([6141000000000], [3105000000000]) (some (7, 1, 5)) (some (7, 1, 5)) (.next ([5601000000000],
      [4104000000000]) (some (7, 1, 5)) (some (7, 1, 5)) (.next ([5520000000000], [4185000000000])
      (some (7, 1, 5)) (some (7, 1, 5)) (.next ([540000000000], [540000000000]) (some (7, 1, 5))
      (some (7, 1, 5)) (.next ([4521000000000], [4644000000000]) (some (7, 1, 5)) (some (7, 1, 5))
      (.next ([999000000000], [1161000000000]) (some (7, 1, 5)) (some (7, 1, 5)) (.next
      ([459000000000], [540000000000]) (some (7, 1, 5)) (some (7, 1, 5)) (.next ([459000000000],
      [621000000000]) (some (7, 1, 5)) (some (7, 2, 5)) (.next ([1740000000000], [5166000000000])
      (some (7, 2, 5)) (some (7, 2, 5)) (.next ([1395000000000], [5166000000000]) (some (7, 2, 5))
      (some (7, 2, 5)) (.next ([1119000000000], [6246000000000]) (some (7, 2, 5)) (some (7, 2, 5))
      (.next ([774000000000], [6246000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next
      ([120000000000], [6705000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([39000000000],
      [6705000000000]) (some (7, 2, 5)) (some (7, 2, 5)) fan12Owner0Part0))))))))))))))))))))))))
      (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded12_1 : ExcludedOn (model12.B 1 ++ [step12.q]) 9000000000000 (model12.caps 1)
    (model12.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_2 : ExcludedOn (model12.B 2 ++ [step12.q]) 9000000000000 (model12.caps 2)
    (model12.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_4 : ExcludedOn (model12.B 4 ++ [step12.q]) 9000000000000 (model12.caps 4)
    (model12.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_8 : ExcludedOn (model12.B 8 ++ [step12.q]) 9000000000000 (model12.caps 8)
    (model12.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded12_4
    · exact excluded12_5
    · exact excluded12_6
    · exact excluded12_7
    · exact excluded12_8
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
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_1 : ExcludedOn (model13.B 1 ++ [step13.q]) 9000000000000 (model13.caps 1)
    (model13.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_2 : ExcludedOn (model13.B 2 ++ [step13.q]) 9000000000000 (model13.caps 2)
    (model13.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_3 : ExcludedOn (model13.B 3 ++ [step13.q]) 9000000000000 (model13.caps 3)
    (model13.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_4 : ExcludedOn (model13.B 4 ++ [step13.q]) 9000000000000 (model13.caps 4)
    (model13.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000], [450000000000]) (some (6, 0, 2))
      (some (6, 1, 2)) (.next ([3114000000000], [636000000000]) (some (6, 1, 2)) (some (6, 1, 2))
      (.next ([4050000000000], [900000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([2664000000000], [636000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([4314000000000,
      0], [1230000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([2835000000000,
      -9000000000000], [1980000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([2520000000000, -9000000000000], [2430000000000, 9000000000000]) (some (6, 1, 2)) (some (6,
      1, 2)) fan13Owner4Part0)))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded13_3
    · exact excluded13_4
    · exact excluded13_5
    · exact excluded13_6
    · exact excluded13_7
    · exact (hj rfl).elim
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
  refine exclude_checkpoint (.pair 5 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_1 : ExcludedOn (model14.B 1 ++ [step14.q]) 9000000000000 (model14.caps 1)
    (model14.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_2 : ExcludedOn (model14.B 2 ++ [step14.q]) 9000000000000 (model14.caps 2)
    (model14.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_3 : ExcludedOn (model14.B 3 ++ [step14.q]) 9000000000000 (model14.caps 3)
    (model14.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_4 : ExcludedOn (model14.B 4 ++ [step14.q]) 9000000000000 (model14.caps 4)
    (model14.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000], [450000000000]) (some (4, 0, 6))
      (some (4, 6, 6)) (.next ([3114000000000], [636000000000]) (some (4, 6, 6)) (some (4, 6, 6))
      (.next ([4950000000000], [1020000000000]) (some (4, 6, 6)) (some (4, 6, 6)) (.next
      ([4050000000000], [900000000000]) (some (4, 6, 2)) (some (4, 6, 2)) (.next ([2664000000000],
      [636000000000]) (some (4, 6, 2)) (some (4, 6, 2)) fan14Owner4Part0))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded14_6 : ExcludedOn (model14.B 6 ++ [step14.q]) 9000000000000 (model14.caps 6)
    (model14.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_7 : ExcludedOn (model14.B 7 ++ [step14.q]) 9000000000000 (model14.caps 7)
    (model14.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded14_4
    · exact (hj rfl).elim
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
  refine exclude_checkpoint (.pair 5 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_1 : ExcludedOn (model15.B 1 ++ [step15.q]) 9000000000000 (model15.caps 1)
    (model15.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_2 : ExcludedOn (model15.B 2 ++ [step15.q]) 9000000000000 (model15.caps 2)
    (model15.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_3 : ExcludedOn (model15.B 3 ++ [step15.q]) 9000000000000 (model15.caps 3)
    (model15.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_4 : ExcludedOn (model15.B 4 ++ [step15.q]) 9000000000000 (model15.caps 4)
    (model15.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000], [450000000000]) (some (4, 0, 6))
      (some (4, 1, 6)) (.next ([3114000000000], [636000000000]) (some (4, 1, 6)) (some (4, 1, 6))
      (.next ([4050000000000], [900000000000]) (some (4, 1, 6)) (some (4, 1, 6)) (.next
      ([6930000000000, 9000000000000], [1695000000000, -9000000000000]) (some (4, 1, 6)) (some (4,
      1, 6)) (.next ([4314000000000, 0], [1230000000000, 9000000000000]) (some (4, 1, 6)) (some (4,
      1, 6)) (.next ([4950000000000], [3675000000000]) (some (4, 1, 6)) (some (4, 1, 6)) (.next
      ([2520000000000, -9000000000000], [2430000000000, 9000000000000]) (some (4, 1, 6)) (some (4,
      1, 6)) (.next ([2970000000000, -9000000000000], [3675000000000, 0]) (some (4, 1, 6)) (some (4,
      1, 6)) (.next ([2070000000000, -9000000000000], [2880000000000, 9000000000000]) (some (4, 1,
      6)) (some (4, 6, 6)) fan15Owner4Part0)))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_6 : ExcludedOn (model15.B 6 ++ [step15.q]) 9000000000000 (model15.caps 6)
    (model15.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4050000000000, 0], [3345000000000,
      -9000000000000]) (some (3, 3, 1)) (some (3, 3, 2)) (.next ([1980000000000, 9000000000000],
      [1980000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([4050000000000],
      [5325000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2070000000000, -9000000000000],
      [7305000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1980000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-3345000000000,
      9000000000000], [7395000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next
      ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-5325000000000], [9375000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-7305000000000, -9000000000000], [9375000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.terminal (some (3, 1, 2)) (some (3, 1, 3)) (some (3, 1, 3))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_7 : ExcludedOn (model15.B 7 ++ [step15.q]) 9000000000000 (model15.caps 7)
    (model15.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded15_3
    · exact excluded15_4
    · exact (hj rfl).elim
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

end Sint220000230000
end ConwaySoifer.Simplified.Certificates
