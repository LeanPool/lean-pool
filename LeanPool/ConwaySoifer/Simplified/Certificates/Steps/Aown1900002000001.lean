/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown190000200000

/-!
# Aown 190000 200000 1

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown190000200000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown190000200000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part0 : FanWitness := (.next ([-945000000000], [2280000000000]) (some (0, 5, 10))
    (some (0, 5, 10)) (.next ([-4260000000000], [9945000000000]) (some (0, 5, 10)) (some (0, 5, 10))
    (.next ([-831000000000, -2400000000000], [1857000000000, 4800000000000]) (some (0, 5, 10)) (some
    (0, 5, 10)) (.next ([-945000000000], [2085000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-4455000000000], [9765000000000]) (some (0, 5, 10)) (some (0, 6, 10)) (.next ([-180000000000],
    [375000000000]) (some (0, 6, 10)) (some (0, 6, 10)) (.next ([-4635000000000], [9570000000000])
    (some (0, 6, 10)) (some (0, 6, 10)) (.next ([-4635000000000], [9375000000000]) (some (0, 6, 10))
    (some (0, 6, 10)) (.next ([-375000000000], [750000000000]) (some (0, 6, 10)) (some (0, 6, 10))
    (.next ([-3690000000000], [7290000000000]) (some (0, 6, 10)) (some (1, 6, 10)) (.next
    ([-195000000000], [375000000000]) (some (1, 6, 10)) (some (1, 10, 10)) (.next ([-537000000000,
    -4800000000000], [1026000000000, 2400000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1254000000000, 2400000000000], [2166000000000, 2400000000000]) (some (1, 10, 10)) (some (1,
    10, 10)) (.next ([-570000000000], [945000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1140000000000], [1710000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-390000000000], [570000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1710000000000], [2475000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-945000000000], [1335000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1335000000000], [1710000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-2085000000000], [2655000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-945000000000], [1140000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-2280000000000], [2655000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1320000000000], [1515000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1287000000000, -4800000000000], [1401000000000, 2400000000000]) (some (1, 10, 10)) (some (1,
    10, 10)) (.terminal (some (1, 10, 10)) (some (1, 10, 10)) (some (1, 10,
    10)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part1 : FanWitness := (.next ([180000000000], [390000000000]) (some (9, 4, 10)) (some
    (9, 4, 10)) (.next ([765000000000], [1710000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next
    ([390000000000], [945000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next ([375000000000],
    [1335000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next ([570000000000], [2085000000000])
    (some (9, 4, 10)) (some (9, 4, 10)) (.next ([195000000000], [945000000000]) (some (9, 4, 10))
    (some (9, 4, 10)) (.next ([375000000000], [2280000000000]) (some (9, 4, 10)) (some (9, 4, 10))
    (.next ([195000000000], [1320000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next
    ([114000000000, -2400000000000], [1287000000000, 4800000000000]) (some (9, 4, 10)) (some (9, 4,
    10)) (.next ([0], [1320000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next ([-81000000000,
    -2400000000000], [1482000000000, 4800000000000]) (some (0, 4, 10)) (some (0, 5, 10)) (.next
    ([-195000000000], [1515000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-375000000000],
    [2655000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-195000000000], [1140000000000])
    (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-570000000000], [2655000000000]) (some (0, 5, 10))
    (some (0, 5, 10)) (.next ([-456000000000, -2400000000000], [1677000000000, 4800000000000]) (some
    (0, 5, 10)) (some (0, 5, 10)) (.next ([-390000000000], [1335000000000]) (some (0, 5, 10)) (some
    (0, 5, 10)) (.next ([-765000000000], [2475000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-180000000000], [570000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-2778000000000,
    4800000000000], [8544000000000, -2400000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-3120000000000], [9375000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-3315000000000], [9570000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-375000000000],
    [945000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-4065000000000], [9945000000000])
    (some (0, 5, 10)) (some (0, 5, 10)) fan9Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part2 : FanWitness := (.next ([1221000000000, 2400000000000], [456000000000,
    2400000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([945000000000], [390000000000])
    (some (10, 2, 10)) (some (10, 2, 10)) (.next ([1710000000000], [765000000000]) (some (10, 2,
    10)) (some (10, 2, 10)) (.next ([390000000000], [180000000000]) (some (10, 2, 10)) (some (10, 2,
    10)) (.next ([5766000000000, 2400000000000], [2778000000000, -4800000000000]) (some (10, 2, 10))
    (some (10, 2, 10)) (.next ([6255000000000], [3120000000000]) (some (7, 2, 10)) (some (7, 2, 10))
    (.next ([6255000000000], [3315000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next
    ([570000000000], [375000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next ([5880000000000],
    [4065000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next ([1335000000000], [945000000000])
    (some (8, 2, 10)) (some (8, 2, 10)) (.next ([5685000000000], [4260000000000]) (some (8, 2, 10))
    (some (8, 2, 10)) (.next ([1026000000000, 2400000000000], [831000000000, 2400000000000]) (some
    (8, 2, 10)) (some (8, 2, 10)) (.next ([1140000000000], [945000000000]) (some (8, 2, 10)) (some
    (8, 2, 10)) (.next ([5310000000000], [4455000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next
    ([195000000000], [180000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next ([4935000000000],
    [4635000000000]) (some (8, 2, 10)) (some (8, 3, 10)) (.next ([4740000000000], [4635000000000])
    (some (8, 3, 10)) (some (8, 3, 10)) (.next ([375000000000], [375000000000]) (some (8, 3, 10))
    (some (8, 3, 10)) (.next ([3600000000000], [3690000000000]) (some (8, 3, 10)) (some (8, 3, 10))
    (.next ([180000000000], [195000000000]) (some (8, 3, 10)) (some (8, 3, 10)) (.next
    ([489000000000, -2400000000000], [537000000000, 4800000000000]) (some (8, 3, 10)) (some (9, 4,
    10)) (.next ([912000000000, 4800000000000], [1254000000000, -2400000000000]) (some (9, 4, 10))
    (some (9, 4, 10)) (.next ([375000000000], [570000000000]) (some (9, 4, 10)) (some (9, 4, 10))
    (.next ([570000000000], [1140000000000]) (some (9, 4, 10)) (some (9, 4, 10))
    fan9Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan10Owner0Part0 : FanWitness := (.next ([-456000000000, -2400000000000], [1677000000000,
    4800000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-390000000000], [1335000000000])
    (some (0, 5, 10)) (some (0, 10, 10)) (.next ([-765000000000], [2475000000000]) (some (0, 10,
    10)) (some (0, 10, 10)) (.next ([-180000000000], [570000000000]) (some (0, 10, 10)) (some (0,
    10, 10)) (.next ([-147000000000, -4800000000000], [456000000000, 2400000000000]) (some (0, 10,
    10)) (some (0, 10, 10)) (.next ([-945000000000], [2280000000000]) (some (0, 10, 10)) (some (0,
    10, 10)) (.next ([-831000000000, -2400000000000], [1857000000000, 4800000000000]) (some (0, 10,
    10)) (some (0, 10, 10)) (.next ([-945000000000], [2085000000000]) (some (0, 10, 10)) (some (0,
    10, 10)) (.next ([-180000000000], [375000000000]) (some (0, 10, 10)) (some (0, 10, 10)) (.next
    ([-375000000000], [750000000000]) (some (0, 10, 10)) (some (0, 10, 10)) (.next ([-195000000000],
    [375000000000]) (some (0, 10, 10)) (some (1, 10, 10)) (.next ([-537000000000, -4800000000000],
    [1026000000000, 2400000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next ([-1254000000000,
    2400000000000], [2166000000000, 2400000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-570000000000], [945000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1140000000000], [1710000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-390000000000], [570000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1710000000000], [2475000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-945000000000], [1335000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1335000000000], [1710000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-2085000000000], [2655000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-945000000000], [1140000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-2280000000000], [2655000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1320000000000], [1515000000000]) (some (1, 10, 10)) (some (1, 10, 10)) (.next
    ([-1287000000000, -4800000000000], [1401000000000, 2400000000000]) (some (1, 10, 10)) (some (1,
    10, 10)) (.terminal (some (1, 10, 10)) (some (1, 10, 10)) (some (1, 10,
    10)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan10Owner0Part1 : FanWitness := (.next ([570000000000], [1140000000000]) (some (9, 4, 10))
    (some (9, 4, 10)) (.next ([180000000000], [390000000000]) (some (9, 4, 10)) (some (9, 4, 10))
    (.next ([765000000000], [1710000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next
    ([390000000000], [945000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next ([375000000000],
    [1335000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next ([570000000000], [2085000000000])
    (some (9, 4, 10)) (some (9, 4, 10)) (.next ([195000000000], [945000000000]) (some (9, 4, 10))
    (some (9, 4, 10)) (.next ([375000000000], [2280000000000]) (some (9, 4, 10)) (some (9, 4, 10))
    (.next ([195000000000], [1320000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next
    ([114000000000, -2400000000000], [1287000000000, 4800000000000]) (some (9, 4, 10)) (some (9, 4,
    10)) (.next ([0], [1320000000000]) (some (9, 4, 10)) (some (9, 4, 10)) (.next ([-81000000000,
    -2400000000000], [1482000000000, 4800000000000]) (some (0, 4, 10)) (some (0, 5, 10)) (.next
    ([-735000000000], [8430000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-930000000000],
    [8805000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-1125000000000], [9000000000000])
    (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-195000000000], [1515000000000]) (some (0, 5, 10))
    (some (0, 5, 10)) (.next ([-375000000000], [2655000000000]) (some (0, 5, 10)) (some (0, 5, 10))
    (.next ([-195000000000], [1140000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-1875000000000], [9375000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-570000000000],
    [2655000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-2070000000000], [9375000000000])
    (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-1500000000000], [6720000000000]) (some (0, 5, 10))
    (some (0, 5, 10)) (.next ([-2265000000000], [9195000000000]) (some (0, 5, 10)) (some (0, 5, 10))
    (.next ([-2445000000000], [9000000000000]) (some (0, 5, 10)) (some (0, 5, 10))
    fan10Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan10Owner0Part2 : FanWitness := (.next ([7875000000000], [1125000000000]) (some (7, 2, 10))
    (some (7, 2, 10)) (.next ([1320000000000], [195000000000]) (some (7, 2, 10)) (some (7, 2, 10))
    (.next ([2280000000000], [375000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next
    ([945000000000], [195000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next ([7500000000000],
    [1875000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next ([2085000000000], [570000000000])
    (some (7, 2, 10)) (some (7, 2, 10)) (.next ([7305000000000], [2070000000000]) (some (7, 2, 10))
    (some (7, 2, 10)) (.next ([5220000000000], [1500000000000]) (some (7, 2, 10)) (some (7, 2, 10))
    (.next ([6930000000000], [2265000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next
    ([6555000000000], [2445000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next ([1221000000000,
    2400000000000], [456000000000, 2400000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next
    ([945000000000], [390000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next ([1710000000000],
    [765000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next ([390000000000], [180000000000])
    (some (7, 2, 10)) (some (7, 2, 10)) (.next ([309000000000, -2400000000000], [147000000000,
    4800000000000]) (some (7, 2, 10)) (some (7, 2, 10)) (.next ([1335000000000], [945000000000])
    (some (7, 2, 10)) (some (8, 2, 10)) (.next ([1026000000000, 2400000000000], [831000000000,
    2400000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next ([1140000000000], [945000000000])
    (some (8, 2, 10)) (some (8, 2, 10)) (.next ([195000000000], [180000000000]) (some (8, 2, 10))
    (some (8, 2, 10)) (.next ([375000000000], [375000000000]) (some (8, 2, 10)) (some (8, 3, 10))
    (.next ([180000000000], [195000000000]) (some (8, 3, 10)) (some (8, 3, 10)) (.next
    ([489000000000, -2400000000000], [537000000000, 4800000000000]) (some (8, 3, 10)) (some (9, 4,
    10)) (.next ([912000000000, 4800000000000], [1254000000000, -2400000000000]) (some (9, 4, 10))
    (some (9, 4, 10)) (.next ([375000000000], [570000000000]) (some (9, 4, 10)) (some (9, 4, 10))
    fan10Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan13Owner0Part0 : FanWitness := (.next ([-2604000000000, 2400000000000], [8088000000000,
    -4800000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-3435000000000], [9945000000000])
    (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-3630000000000], [9945000000000]) (some (0, 5, 10))
    (some (0, 5, 10)) (.next ([-375000000000], [945000000000]) (some (0, 5, 10)) (some (0, 5, 10))
    (.next ([-945000000000], [2280000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-831000000000, -2400000000000], [1857000000000, 4800000000000]) (some (0, 5, 10)) (some (0, 5,
    10)) (.next ([-945000000000], [2085000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-180000000000], [375000000000]) (some (0, 5, 10)) (some (0, 6, 10)) (.next ([-375000000000],
    [750000000000]) (some (0, 6, 10)) (some (0, 6, 10)) (.next ([-195000000000], [375000000000])
    (some (0, 6, 10)) (some (1, 6, 10)) (.next ([-4770000000000], [9000000000000]) (some (1, 6, 10))
    (some (1, 6, 10)) (.next ([-1026000000000, -2400000000000], [1857000000000, 4800000000000])
    (some (1, 6, 10)) (some (1, 6, 10)) (.next ([-1254000000000, 2400000000000], [2166000000000,
    2400000000000]) (some (1, 6, 10)) (some (1, 6, 10)) (.next ([-570000000000], [945000000000])
    (some (1, 6, 10)) (some (1, 6, 10)) (.next ([-1140000000000], [1710000000000]) (some (1, 6, 10))
    (some (1, 6, 10)) (.next ([-390000000000], [570000000000]) (some (1, 6, 10)) (some (1, 6, 10))
    (.next ([-1710000000000], [2475000000000]) (some (1, 6, 10)) (some (1, 6, 10)) (.next
    ([-945000000000], [1335000000000]) (some (1, 6, 10)) (some (1, 6, 10)) (.next ([-1335000000000],
    [1710000000000]) (some (1, 6, 10)) (some (1, 6, 10)) (.next ([-2085000000000], [2655000000000])
    (some (1, 6, 10)) (some (1, 6, 10)) (.next ([-945000000000], [1140000000000]) (some (1, 6, 10))
    (some (1, 6, 10)) (.next ([-2280000000000], [2655000000000]) (some (1, 6, 10)) (some (1, 6, 10))
    (.next ([-1320000000000], [1515000000000]) (some (1, 6, 10)) (some (1, 6, 10)) (.next
    ([-1287000000000, -4800000000000], [1401000000000, 2400000000000]) (some (1, 6, 10)) (some (1,
    6, 10)) (.terminal (some (1, 6, 10)) (some (1, 6, 10)) (some (1, 6,
    10)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan13Owner0Part1 : FanWitness := (.next ([765000000000], [1710000000000]) (some (10, 4, 10))
    (some (10, 4, 10)) (.next ([390000000000], [945000000000]) (some (10, 4, 10)) (some (10, 4, 10))
    (.next ([375000000000], [1335000000000]) (some (10, 4, 10)) (some (10, 4, 10)) (.next
    ([570000000000], [2085000000000]) (some (10, 4, 10)) (some (10, 4, 10)) (.next ([195000000000],
    [945000000000]) (some (10, 4, 10)) (some (10, 4, 10)) (.next ([375000000000], [2280000000000])
    (some (10, 4, 10)) (some (10, 4, 10)) (.next ([195000000000], [1320000000000]) (some (10, 4,
    10)) (some (10, 4, 10)) (.next ([114000000000, -2400000000000], [1287000000000, 4800000000000])
    (some (10, 4, 10)) (some (10, 4, 10)) (.next ([0], [1320000000000]) (some (10, 4, 10)) (some
    (10, 4, 10)) (.next ([-81000000000, -2400000000000], [1482000000000, 4800000000000]) (some (10,
    4, 10)) (some (10, 5, 10)) (.next ([-195000000000], [1515000000000]) (some (10, 5, 10)) (some
    (10, 5, 10)) (.next ([-375000000000], [2655000000000]) (some (10, 5, 10)) (some (10, 5, 10))
    (.next ([-195000000000], [1140000000000]) (some (10, 5, 10)) (some (10, 5, 10)) (.next
    ([-570000000000], [2655000000000]) (some (10, 5, 10)) (some (10, 5, 10)) (.next
    ([-2115000000000], [8625000000000]) (some (10, 5, 10)) (some (10, 5, 10)) (.next
    ([-2115000000000], [8430000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-2490000000000], [9375000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-456000000000,
    -2400000000000], [1677000000000, 4800000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-2295000000000], [8235000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next
    ([-2685000000000], [9570000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-390000000000],
    [1335000000000]) (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-765000000000], [2475000000000])
    (some (0, 5, 10)) (some (0, 5, 10)) (.next ([-3060000000000], [9765000000000]) (some (0, 5, 10))
    (some (0, 5, 10)) (.next ([-180000000000], [570000000000]) (some (0, 5, 10)) (some (0, 5, 10))
    fan13Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan13Owner0Part2 : FanWitness := (.next ([6885000000000], [2490000000000]) (some (10, 2, 6))
    (some (10, 2, 6)) (.next ([1221000000000, 2400000000000], [456000000000, 2400000000000]) (some
    (10, 2, 6)) (some (10, 2, 6)) (.next ([5940000000000], [2295000000000]) (some (10, 2, 6)) (some
    (10, 2, 6)) (.next ([6885000000000], [2685000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
    ([945000000000], [390000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([1710000000000],
    [765000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([6705000000000], [3060000000000])
    (some (10, 2, 6)) (some (10, 2, 6)) (.next ([390000000000], [180000000000]) (some (10, 2, 6))
    (some (10, 2, 6)) (.next ([5484000000000, -2400000000000], [2604000000000, -2400000000000])
    (some (10, 2, 6)) (some (10, 2, 6)) (.next ([6510000000000], [3435000000000]) (some (10, 2, 6))
    (some (10, 2, 6)) (.next ([6315000000000], [3630000000000]) (some (10, 2, 6)) (some (10, 2, 6))
    (.next ([570000000000], [375000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
    ([1335000000000], [945000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([1026000000000,
    2400000000000], [831000000000, 2400000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
    ([1140000000000], [945000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([195000000000],
    [180000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next ([375000000000], [375000000000])
    (some (10, 2, 6)) (some (10, 3, 6)) (.next ([180000000000], [195000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) (.next ([4230000000000], [4770000000000]) (some (10, 3, 6)) (some (10, 4, 6))
    (.next ([831000000000, 2400000000000], [1026000000000, 2400000000000]) (some (10, 4, 6)) (some
    (10, 4, 10)) (.next ([912000000000, 4800000000000], [1254000000000, -2400000000000]) (some (10,
    4, 10)) (some (10, 4, 10)) (.next ([375000000000], [570000000000]) (some (10, 4, 10)) (some (10,
    4, 10)) (.next ([570000000000], [1140000000000]) (some (10, 4, 10)) (some (10, 4, 10)) (.next
    ([180000000000], [390000000000]) (some (10, 4, 10)) (some (10, 4, 10))
    fan13Owner0Part1))))))))))))))))))))))))

theorem excluded8_1 : ExcludedOn (model8.B 1 ++ [step8.q]) 9000000000000 (model8.caps 1) (model8.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_2 : ExcludedOn (model8.B 2 ++ [step8.q]) 9000000000000 (model8.caps 2) (model8.ord
    2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7290000000000], [1710000000000]) (some (0, 3,
      1)) (some (0, 3, 1)) (.next ([7290000000000, -9000000000000], [1710000000000, 9000000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([5580000000000, -9000000000000], [1710000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([5580000000000, -9000000000000],
      [3420000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([1710000000000,
      9000000000000], [1710000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0,
      9000000000000], [7290000000000, -9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([0,
      0], [1710000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-1710000000000], [9000000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([-1710000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-1710000000000, -9000000000000], [7290000000000, 0]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-3420000000000, -9000000000000], [9000000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-1710000000000, -9000000000000], [3420000000000, 18000000000000]) (some (0, 3, 2))
      (some (3, 3, 2)) (.next ([-7290000000000, 9000000000000], [7290000000000, 0]) (some (3, 3, 2))
      (some (3, 3, 2)) (.terminal (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_3 : ExcludedOn (model8.B 3 ++ [step8.q]) 9000000000000 (model8.caps 3) (model8.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_4 : ExcludedOn (model8.B 4 ++ [step8.q]) 9000000000000 (model8.caps 4) (model8.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_5 : ExcludedOn (model8.B 5 ++ [step8.q]) 9000000000000 (model8.caps 5) (model8.ord
    5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_6 : ExcludedOn (model8.B 6 ++ [step8.q]) 9000000000000 (model8.caps 6) (model8.ord
    6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7290000000000, -9000000000000], [0,
      9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([1710000000000, 9000000000000],
      [1710000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([3420000000000,
      9000000000000], [5580000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next
      ([1710000000000], [7290000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1710000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, -9000000000000],
      [7290000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-1710000000000, -9000000000000],
      [3420000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-5580000000000,
      9000000000000], [9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([-7290000000000],
      [9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1,
      3)) (some (0, 1, 3))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded8_7 : ExcludedOn (model8.B 7 ++ [step8.q]) 9000000000000 (model8.caps 7) (model8.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded9_0 : ExcludedOn (model9.B 0 ++ [step9.q]) 9000000000000 (model9.caps 0) (model9.ord
    0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1401000000000, 2400000000000], [81000000000,
      2400000000000]) (some (10, 1, 10)) (some (10, 2, 10)) (.next ([1320000000000], [195000000000])
      (some (10, 2, 10)) (some (10, 2, 10)) (.next ([2280000000000], [375000000000]) (some (10, 2,
      10)) (some (10, 2, 10)) (.next ([945000000000], [195000000000]) (some (10, 2, 10)) (some (10,
      2, 10)) (.next ([2085000000000], [570000000000]) (some (10, 2, 10)) (some (10, 2, 10))
      fan9Owner0Part2)))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_1 : ExcludedOn (model9.B 1 ++ [step9.q]) 9000000000000 (model9.caps 1) (model9.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3690000000000], [810000000000]) none none (.next
      ([1710000000000, 9000000000000], [1710000000000, 9000000000000]) none none (.next
      ([1710000000000, 9000000000000], [2790000000000, -9000000000000]) none none (.next
      ([1710000000000, 9000000000000], [3690000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0, 0], [1980000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-810000000000], [4500000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1710000000000,
      -9000000000000], [3420000000000, 18000000000000]) (some (3, 1, 2)) none (.next
      ([-2790000000000, 9000000000000], [4500000000000, 0]) none none (.next ([-3690000000000],
      [5400000000000, 9000000000000]) none none (.terminal none none none))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_3 : ExcludedOn (model9.B 3 ++ [step9.q]) 9000000000000 (model9.caps 3) (model9.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_4 : ExcludedOn (model9.B 4 ++ [step9.q]) 9000000000000 (model9.caps 4) (model9.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([3690000000000], [3600000000000, -9000000000000])
      (some (2, 0, 1)) (some (3, 0, 2)) (.next ([3690000000000], [5310000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1980000000000, -9000000000000], [5310000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1710000000000, 9000000000000], [5580000000000, -18000000000000])
      (some (3, 0, 2)) (some (4, 0, 2)) (.next ([1710000000000, 9000000000000], [7290000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [7290000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3600000000000, 9000000000000],
      [7290000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5310000000000],
      [9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5310000000000, 0],
      [7290000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5580000000000,
      18000000000000], [7290000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-7290000000000, 9000000000000], [9000000000000, 0]) (some (4, 0, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (0, 1, 2)) (some (4, 1, 2))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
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
    · exact excluded9_0
    · exact excluded9_1
    · exact (hj rfl).elim
    · exact excluded9_3
    · exact excluded9_4
    · exact excluded9_5
    · exact excluded9_6
    · exact excluded9_7
    · exact excluded9_8
    · exact excluded9_9
theorem next9 : model9.insert step9 = model10 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded10_0 : ExcludedOn (model10.B 0 ++ [step10.q]) 9000000000000 (model10.caps 0)
    (model10.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1401000000000, 2400000000000], [81000000000,
      2400000000000]) (some (10, 1, 10)) (some (10, 2, 10)) (.next ([7695000000000], [735000000000])
      (some (10, 2, 10)) (some (7, 2, 10)) (.next ([7875000000000], [930000000000]) (some (7, 2,
      10)) (some (7, 2, 10)) fan10Owner0Part2)))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_1 : ExcludedOn (model10.B 1 ++ [step10.q]) 9000000000000 (model10.caps 1)
    (model10.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([360000000000, -9000000000000], [210000000000,
      9000000000000]) none none (.next ([2070000000000], [3000000000000]) none none (.next
      ([1710000000000, 9000000000000], [2790000000000, -9000000000000]) none none (.next
      ([1140000000000, 9000000000000], [2070000000000]) none none (.next ([0], [6210000000000,
      9000000000000]) none none (.next ([-210000000000, -9000000000000], [570000000000, 0]) none
      none (.next ([-3000000000000], [5070000000000]) none none (.next ([-2790000000000,
      9000000000000], [4500000000000, 0]) none none (.next ([-2070000000000], [3210000000000,
      9000000000000]) none none (.terminal none none none))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_3 : ExcludedOn (model10.B 3 ++ [step10.q]) 9000000000000 (model10.caps 3)
    (model10.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_4 : ExcludedOn (model10.B 4 ++ [step10.q]) 9000000000000 (model10.caps 4)
    (model10.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_5 : ExcludedOn (model10.B 5 ++ [step10.q]) 9000000000000 (model10.caps 5)
    (model10.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_6 : ExcludedOn (model10.B 6 ++ [step10.q]) 9000000000000 (model10.caps 6)
    (model10.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded10_7 : ExcludedOn (model10.B 7 ++ [step10.q]) 9000000000000 (model10.caps 7)
    (model10.ord 7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([360000000000, -9000000000000], [210000000000,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2070000000000], [5790000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1710000000000, 9000000000000],
      [5580000000000, -18000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2070000000000],
      [7500000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([1710000000000, 9000000000000],
      [7290000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([360000000000,
      -9000000000000], [7500000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [7290000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([-210000000000,
      -9000000000000], [570000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-5790000000000,
      9000000000000], [7860000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-5580000000000, 18000000000000], [7290000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-7500000000000], [9570000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-7290000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-7500000000000, 0], [7860000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact (hj rfl).elim
    · exact excluded10_3
    · exact excluded10_4
    · exact excluded10_5
    · exact excluded10_6
    · exact excluded10_7
    · exact excluded10_8
    · exact excluded10_9
theorem next10 : model10.insert step10 = model11 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded11_0 : ExcludedOn (model11.B 0 ++ [step11.q]) 9000000000000 (model11.caps 0)
    (model11.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_2 : ExcludedOn (model11.B 2 ++ [step11.q]) 9000000000000 (model11.caps 2)
    (model11.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_3 : ExcludedOn (model11.B 3 ++ [step11.q]) 9000000000000 (model11.caps 3)
    (model11.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_4 : ExcludedOn (model11.B 4 ++ [step11.q]) 9000000000000 (model11.caps 4)
    (model11.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_5 : ExcludedOn (model11.B 5 ++ [step11.q]) 9000000000000 (model11.caps 5)
    (model11.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_6 : ExcludedOn (model11.B 6 ++ [step11.q]) 9000000000000 (model11.caps 6)
    (model11.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_7 : ExcludedOn (model11.B 7 ++ [step11.q]) 9000000000000 (model11.caps 7)
    (model11.ord 7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2535000000000, -9000000000000], [1710000000000,
      9000000000000]) (some (2, 0, 1)) (some (3, 0, 2)) (.next ([1710000000000, 9000000000000],
      [3045000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1710000000000,
      9000000000000], [5580000000000, -18000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next
      ([1710000000000, 9000000000000], [7290000000000, -9000000000000]) (some (3, 0, 2)) (some (3,
      0, 2)) (.next ([0, 0], [7290000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2))
      (.next ([-1710000000000, -9000000000000], [4245000000000]) (some (0, 0, 2)) (some (0, 0, 2))
      (.next ([-3045000000000, 9000000000000], [4755000000000, 0]) (some (0, 0, 2)) (some (0, 0, 2))
      (.next ([-5580000000000, 18000000000000], [7290000000000, -9000000000000]) (some (0, 0, 2))
      (some (0, 4, 2)) (.next ([-7290000000000, 9000000000000], [9000000000000, 0]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 1, 2)) (some (0, 4, 2))))))))))))) (den
      := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact (hj rfl).elim
    · exact excluded11_2
    · exact excluded11_3
    · exact excluded11_4
    · exact excluded11_5
    · exact excluded11_6
    · exact excluded11_7
    · exact excluded11_8
    · exact excluded11_9
theorem next11 : model11.insert step11 = model12 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded12_0 : ExcludedOn (model12.B 0 ++ [step12.q]) 9000000000000 (model12.caps 0)
    (model12.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_1 : ExcludedOn (model12.B 1 ++ [step12.q]) 9000000000000 (model12.caps 1)
    (model12.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) none none (.next ([1710000000000, 9000000000000], [3045000000000,
      -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([1710000000000, 9000000000000],
      [4725000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0],
      [6465000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1710000000000,
      -9000000000000], [3420000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-3045000000000, 9000000000000], [4755000000000, 0]) (some (0, 1, 3)) (some (1, 1, 3)) (.next
      ([-4725000000000, 9000000000000], [6435000000000, 0]) (some (1, 1, 3)) (some (1, 1, 3))
      (.terminal (some (1, 1, 3)) none none))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded12_2 : ExcludedOn (model12.B 2 ++ [step12.q]) 9000000000000 (model12.caps 2)
    (model12.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_3 : ExcludedOn (model12.B 3 ++ [step12.q]) 9000000000000 (model12.caps 3)
    (model12.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_4 : ExcludedOn (model12.B 4 ++ [step12.q]) 9000000000000 (model12.caps 4)
    (model12.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded12_3
    · exact excluded12_4
    · exact excluded12_5
    · exact excluded12_6
    · exact (hj rfl).elim
    · exact excluded12_8
    · exact excluded12_9
theorem next12 : model12.insert step12 = model13 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded13_0 : ExcludedOn (model13.B 0 ++ [step13.q]) 9000000000000 (model13.caps 0)
    (model13.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1401000000000, 2400000000000], [81000000000,
      2400000000000]) (some (10, 1, 6)) (some (10, 2, 6)) (.next ([1320000000000], [195000000000])
      (some (10, 2, 6)) (some (10, 2, 6)) (.next ([2280000000000], [375000000000]) (some (10, 2, 6))
      (some (10, 2, 6)) (.next ([945000000000], [195000000000]) (some (10, 2, 6)) (some (10, 2, 6))
      (.next ([2085000000000], [570000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([6510000000000], [2115000000000]) (some (10, 2, 6)) (some (10, 2, 6)) (.next
      ([6315000000000], [2115000000000]) (some (10, 2, 6)) (some (10, 2, 6))
      fan13Owner0Part2)))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded13_1 : ExcludedOn (model13.B 1 ++ [step13.q]) 9000000000000 (model13.caps 1)
    (model13.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_2 : ExcludedOn (model13.B 2 ++ [step13.q]) 9000000000000 (model13.caps 2)
    (model13.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_4 : ExcludedOn (model13.B 4 ++ [step13.q]) 9000000000000 (model13.caps 4)
    (model13.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded14_1 : ExcludedOn (model14.B 1 ++ [step14.q]) 9000000000000 (model14.caps 1)
    (model14.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7290000000000, 9000000000000], [1290000000000,
      -9000000000000]) none none (.next ([3870000000000, -9000000000000], [3000000000000, 0]) (some
      (3, 1, 2)) (some (3, 1, 2)) (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1710000000000, 9000000000000],
      [3045000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([825000000000],
      [7755000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0], [6465000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1290000000000, 9000000000000],
      [8580000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3000000000000, 0],
      [6870000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1710000000000,
      -9000000000000], [3420000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-3045000000000, 9000000000000], [4755000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-7755000000000], [8580000000000]) (some (3, 1, 2)) none (.terminal none none
      none))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded14_2 : ExcludedOn (model14.B 2 ++ [step14.q]) 9000000000000 (model14.caps 2)
    (model14.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3000000000000], [420000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7500000000000, 0], [1140000000000, 9000000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([7290000000000, -9000000000000], [1710000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5310000000000, 0], [1710000000000, 9000000000000])
      (some (0, 4, 1)) (some (0, 4, 1)) (.next ([4080000000000], [2430000000000]) (some (0, 4, 1))
      (some (0, 4, 1)) (.next ([3870000000000, -9000000000000], [3000000000000, 0]) (some (0, 1, 1))
      (some (0, 1, 1)) (.next ([1890000000000], [3000000000000]) (some (0, 1, 1)) (some (0, 1, 1))
      (.next ([1290000000000, -9000000000000], [2130000000000, 9000000000000]) (some (0, 1, 1))
      (some (0, 1, 1)) (.next ([570000000000], [1620000000000]) (some (0, 1, 1)) (some (0, 1, 1))
      (.next ([570000000000], [6930000000000]) (some (0, 1, 1)) (some (0, 1, 2)) (.next ([0, 0],
      [1710000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-420000000000],
      [3420000000000]) (some (0, 1, 2)) (some (0, 1, 3)) (.next ([-1140000000000, -9000000000000],
      [8640000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1710000000000,
      -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1710000000000, -9000000000000], [7020000000000, 9000000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-2430000000000], [6510000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-3000000000000, 0], [6870000000000, -9000000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-3000000000000], [4890000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2130000000000, -9000000000000], [3420000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1620000000000], [2190000000000]) (some (0, 1, 3)) (some (4, 1, 3)) (.next
      ([-6930000000000], [7500000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.terminal (some (4, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded14_3 : ExcludedOn (model14.B 3 ++ [step14.q]) 9000000000000 (model14.caps 3)
    (model14.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3420000000000], [60000000000]) (some (1, 0, 3))
      (some (2, 0, 3)) (.next ([5940000000000], [1710000000000, 9000000000000]) (some (2, 0, 3))
      (some (2, 0, 3)) (.next ([3420000000000], [6000000000000]) (some (2, 0, 3)) (some (2, 0, 3))
      (.next ([1710000000000, -9000000000000], [7710000000000, 9000000000000]) (some (2, 0, 3))
      (some (2, 0, 3)) (.next ([0], [1710000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 3,
      3)) (.next ([-60000000000], [3480000000000]) (some (0, 3, 3)) (some (0, 3, 3)) (.next
      ([-1710000000000, -9000000000000], [7650000000000, 9000000000000]) (some (0, 3, 1)) (some (0,
      3, 1)) (.next ([-6000000000000], [9420000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-7710000000000, -9000000000000], [9420000000000]) (some (0, 3, 1)) (some (0, 3, 1))
      (.terminal (some (0, 3, 1)) (some (0, 3, 1)) (some (0, 3, 1))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded14_4 : ExcludedOn (model14.B 4 ++ [step14.q]) 9000000000000 (model14.caps 4)
    (model14.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_5 : ExcludedOn (model14.B 5 ++ [step14.q]) 9000000000000 (model14.caps 5)
    (model14.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_6 : ExcludedOn (model14.B 6 ++ [step14.q]) 9000000000000 (model14.caps 6)
    (model14.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_7 : ExcludedOn (model14.B 7 ++ [step14.q]) 9000000000000 (model14.caps 7)
    (model14.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded14_1
    · exact excluded14_2
    · exact excluded14_3
    · exact excluded14_4
    · exact excluded14_5
    · exact excluded14_6
    · exact excluded14_7
    · exact excluded14_8
    · exact excluded14_9
theorem next14 : model14.insert step14 = model15 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded15_1 : ExcludedOn (model15.B 1 ++ [step15.q]) 9000000000000 (model15.caps 1)
    (model15.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5985000000000, 9000000000000], [390000000000,
      -9000000000000]) none none (.next ([6375000000000], [480000000000]) none none (.next
      ([2565000000000, -9000000000000], [2100000000000, 0]) none none (.next ([1710000000000,
      9000000000000], [1710000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([1710000000000, 9000000000000], [3045000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([0], [6465000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-390000000000, 9000000000000], [6375000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-480000000000], [6855000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2100000000000,
      0], [4665000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-1710000000000, -9000000000000], [3420000000000, 18000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-3045000000000, 9000000000000], [4755000000000, 0]) (some (3, 1, 2)) (some (3,
      1, 2)) (.terminal (some (3, 1, 2)) none none))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_2 : ExcludedOn (model15.B 2 ++ [step15.q]) 9000000000000 (model15.caps 2)
    (model15.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7500000000000, 0], [1140000000000,
      9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([7290000000000, -9000000000000],
      [1710000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([5310000000000, 0],
      [1710000000000, 9000000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([2775000000000],
      [1530000000000]) (some (0, 4, 1)) (some (0, 4, 1)) (.next ([360000000000, -9000000000000],
      [210000000000, 9000000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([2100000000000],
      [2625000000000]) (some (0, 1, 1)) (some (0, 1, 1)) (.next ([570000000000], [1620000000000])
      (some (0, 1, 1)) (some (0, 1, 1)) (.next ([585000000000], [2100000000000]) (some (0, 1, 1))
      (some (0, 1, 2)) (.next ([570000000000], [6930000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([0, 0], [1710000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-1140000000000, -9000000000000], [8640000000000, 9000000000000]) (some (0, 1, 2)) (some (0,
      1, 3)) (.next ([-1710000000000, -9000000000000], [9000000000000, 0]) (some (0, 1, 3)) (some
      (0, 1, 3)) (.next ([-1710000000000, -9000000000000], [7020000000000, 9000000000000]) (some (0,
      1, 3)) (some (0, 1, 3)) (.next ([-1530000000000], [4305000000000]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-210000000000, -9000000000000], [570000000000, 0]) (some (0, 1, 3)) (some (0,
      1, 3)) (.next ([-2625000000000], [4725000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1620000000000], [2190000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2100000000000], [2685000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-6930000000000], [7500000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some (0, 1,
      3)) (some (4, 1, 0)) (some (4, 1, 3))))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_3 : ExcludedOn (model15.B 3 ++ [step15.q]) 9000000000000 (model15.caps 3)
    (model15.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_4 : ExcludedOn (model15.B 4 ++ [step15.q]) 9000000000000 (model15.caps 4)
    (model15.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_5 : ExcludedOn (model15.B 5 ++ [step15.q]) 9000000000000 (model15.caps 5)
    (model15.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_6 : ExcludedOn (model15.B 6 ++ [step15.q]) 9000000000000 (model15.caps 6)
    (model15.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_7 : ExcludedOn (model15.B 7 ++ [step15.q]) 9000000000000 (model15.caps 7)
    (model15.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded15_1
    · exact excluded15_2
    · exact excluded15_3
    · exact excluded15_4
    · exact excluded15_5
    · exact excluded15_6
    · exact excluded15_7
    · exact excluded15_8
    · exact excluded15_9
theorem next15 : model15.insert step15 = model16 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

end Aown190000200000
end ConwaySoifer.Simplified.Certificates
