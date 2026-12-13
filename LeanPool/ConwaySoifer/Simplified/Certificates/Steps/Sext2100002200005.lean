/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext210000220000

/-!
# Sext 210000 220000 5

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext210000220000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext210000220000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan41Owner4Part0 : FanWitness := (.next ([1890000000000, 9000000000000], [4887000000000,
    -9000000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([765000000000], [2025000000000])
    (some (6, 1, 3)) (some (6, 1, 3)) (.next ([2502000000000], [6777000000000]) (some (6, 1, 3))
    (some (6, 1, 3)) (.next ([612000000000, -9000000000000], [1890000000000, 9000000000000]) (some
    (6, 1, 3)) (some (6, 1, 3)) (.next ([1377000000000], [7290000000000]) (some (6, 1, 3)) (some (6,
    1, 3)) (.next ([765000000000, 9000000000000], [5400000000000, -9000000000000]) (some (6, 1, 3))
    (some (6, 1, 3)) (.next ([612000000000], [5265000000000]) (some (6, 1, 3)) (some (6, 1, 3))
    (.next ([0, 9000000000000], [3375000000000, -9000000000000]) (some (6, 1, 3)) (some (6, 1, 3))
    (.next ([0], [4545000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([-1125000000000],
    [7290000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([-1170000000000], [6435000000000])
    (some (6, 1, 3)) (some (6, 1, 3)) (.next ([-1890000000000], [5265000000000]) (some (6, 1, 3))
    (some (6, 1, 3)) (.next ([-1512000000000], [3402000000000]) (some (6, 1, 3)) (some (6, 1, 3))
    (.next ([-612000000000], [1125000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
    ([-4545000000000], [6777000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([-4545000000000],
    [6435000000000, 9000000000000]) (some (6, 1, 3)) (some (6, 2, 3)) (.next ([-4887000000000,
    9000000000000], [6777000000000]) (some (6, 2, 3)) (some (6, 2, 3)) (.next ([-2025000000000],
    [2790000000000]) (some (6, 2, 3)) (some (6, 2, 3)) (.next ([-6777000000000], [9279000000000])
    (some (6, 2, 3)) (some (6, 2, 4)) (.next ([-1890000000000, -9000000000000], [2502000000000])
    (some (6, 2, 4)) (some (6, 2, 4)) (.next ([-7290000000000], [8667000000000]) (some (6, 2, 4))
    (some (6, 2, 4)) (.next ([-5400000000000, 9000000000000], [6165000000000]) (some (6, 2, 4))
    (some (6, 2, 4)) (.next ([-5265000000000], [5877000000000]) (some (6, 2, 4)) (some (6, 2, 4))
    (.next ([-3375000000000, 9000000000000], [3375000000000]) (some (6, 2, 4)) (some (6, 2, 6))
    (.terminal (some (6, 2, 6)) (some (0, 2, 6)) (some (6, 2, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan43Owner4Part0 : FanWitness := (.next ([2232000000000], [4545000000000]) (some (6, 1, 3))
    (some (6, 1, 3)) (.next ([1890000000000, 9000000000000], [4545000000000]) (some (6, 1, 3)) (some
    (6, 1, 3)) (.next ([1890000000000, 9000000000000], [4887000000000, -9000000000000]) (some (6, 1,
    3)) (some (6, 1, 3)) (.next ([765000000000], [2025000000000]) (some (6, 1, 3)) (some (6, 1, 3))
    (.next ([1620000000000], [5670000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
    ([765000000000, 9000000000000], [5400000000000, -9000000000000]) (some (6, 1, 3)) (some (6, 1,
    3)) (.next ([0, 9000000000000], [3375000000000, -9000000000000]) (some (6, 1, 3)) (some (6, 1,
    3)) (.next ([0], [4545000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([-1125000000000],
    [7290000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1170000000000], [6435000000000])
    (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1890000000000], [5265000000000]) (some (0, 1, 3))
    (some (0, 1, 3)) (.next ([-1512000000000], [3402000000000]) (some (0, 1, 3)) (some (0, 1, 3))
    (.next ([-3375000000000], [6777000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
    ([-612000000000], [1125000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1863000000000],
    [3375000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-4545000000000], [7947000000000])
    (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3888000000000], [6165000000000]) (some (0, 1, 3))
    (some (0, 1, 3)) (.next ([-4545000000000], [6777000000000]) (some (0, 1, 3)) (some (0, 1, 6))
    (.next ([-4545000000000], [6435000000000, 9000000000000]) (some (0, 1, 6)) (some (0, 2, 6))
    (.next ([-4887000000000, 9000000000000], [6777000000000]) (some (0, 2, 6)) (some (0, 2, 6))
    (.next ([-2025000000000], [2790000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next
    ([-5670000000000], [7290000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-5400000000000,
    9000000000000], [6165000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-3375000000000,
    9000000000000], [3375000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.terminal (some (0, 2, 6))
    (some (0, 2, 6)) (some (0, 2, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan45Owner2Part0 : FanWitness := (.next ([1155000000000], [328500000000]) (some (0, 2, 3)) (some
    (0, 2, 3)) (.next ([4891500000000, 9000000000000], [1890000000000, -9000000000000]) (some (0, 2,
    3)) (some (0, 2, 3)) (.next ([4485000000000], [2625000000000]) (some (0, 2, 3)) (some (0, 2, 3))
    (.next ([3780000000000, 9000000000000], [2985000000000, -9000000000000]) (some (0, 2, 3)) (some
    (0, 2, 3)) (.next ([3001500000000], [3780000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
    ([1080000000000], [1545000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([1890000000000],
    [4875000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([1890000000000, 9000000000000],
    [6030000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([751500000000], [3028500000000])
    (some (0, 2, 3)) (some (0, 2, 3)) (.next ([735000000000], [4140000000000]) (some (0, 2, 3))
    (some (0, 2, 3)) (.next ([0], [6030000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
    ([-16500000000], [1111500000000]) (some (0, 2, 3)) (some (0, 2, 4)) (.next ([-735000000000,
    9000000000000], [7110000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-345000000000],
    [2595000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-328500000000], [1483500000000])
    (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1890000000000, 9000000000000], [6781500000000, 0])
    (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2625000000000], [7110000000000]) (some (0, 2, 4))
    (some (0, 2, 4)) (.next ([-2985000000000, 9000000000000], [6765000000000, 0]) (some (0, 2, 4))
    (some (0, 2, 4)) (.next ([-3780000000000], [6781500000000]) (some (0, 2, 4)) (some (0, 3, 4))
    (.next ([-1545000000000], [2625000000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next
    ([-4875000000000], [6765000000000]) (some (0, 3, 4)) (some (5, 3, 4)) (.next ([-6030000000000,
    0], [7920000000000, 9000000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-3028500000000],
    [3780000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-4140000000000], [4875000000000])
    (some (5, 3, 4)) (some (5, 3, 4)) (.terminal (some (5, 3, 4)) (some (5, 3, 0)) (some (5, 3,
    4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan46Owner3Part0 : FanWitness := (.next ([4515000000000], [2973000000000]) (some (4, 0, 1))
    (some (4, 0, 1)) (.next ([2625000000000], [1890000000000]) (some (4, 0, 1)) (some (4, 0, 1))
    (.next ([3663000000000], [2712000000000]) (some (4, 0, 1)) (some (4, 0, 1)) (.next
    ([3402000000000], [3825000000000]) (some (4, 0, 1)) (some (4, 0, 1)) (.next ([1890000000000],
    [2370000000000]) (some (4, 0, 1)) (some (4, 5, 1)) (.next ([3663000000000, 9000000000000],
    [5337000000000, -9000000000000]) (some (4, 5, 1)) (some (4, 5, 2)) (.next ([1890000000000,
    9000000000000], [4995000000000, -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next
    ([1890000000000, 9000000000000], [5598000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next
    ([1773000000000], [7227000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([1287000000000],
    [5598000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([0, 9000000000000], [2625000000000,
    -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([0], [5598000000000]) (some (4, 5,
    2)) (some (4, 5, 3)) (.next ([-342000000000], [2115000000000]) (some (0, 5, 3)) (some (0, 5, 3))
    (.next ([-2973000000000], [7488000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-1890000000000], [4515000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2712000000000],
    [6375000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-3825000000000], [7227000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2370000000000], [4260000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-5337000000000, 9000000000000], [9000000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-4995000000000, 9000000000000], [6885000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-5598000000000, 0], [7488000000000, 9000000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-7227000000000], [9000000000000]) (some (0, 5, 3)) (some (0, 5, 3))
    (.next ([-5598000000000], [6885000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-2625000000000, 9000000000000], [2625000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal
    (some (0, 5, 3)) (some (0, 5, 3)) (some (0, 5, 3)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan46Owner4Part0 : FanWitness := (.next ([1890000000000, 9000000000000], [4887000000000,
    -9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([765000000000], [2025000000000])
    (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1890000000000, 9000000000000], [5337000000000,
    -9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1620000000000], [5670000000000])
    (some (5, 1, 6)) (some (5, 1, 6)) (.next ([765000000000, 9000000000000], [5400000000000,
    -9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([63000000000], [1062000000000]) (some
    (5, 1, 6)) (some (5, 1, 6)) (.next ([0, 9000000000000], [3375000000000, -9000000000000]) (some
    (5, 1, 3)) (some (5, 1, 3)) (.next ([0], [4545000000000]) (some (5, 1, 3)) (some (5, 1, 3))
    (.next ([-1125000000000], [7290000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
    ([-1170000000000], [6435000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1890000000000],
    [5265000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1512000000000], [3402000000000])
    (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1962000000000], [3852000000000]) (some (0, 1, 3))
    (some (0, 1, 3)) (.next ([-612000000000], [1125000000000]) (some (0, 1, 3)) (some (0, 1, 3))
    (.next ([-4545000000000], [7227000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
    ([-4545000000000], [6777000000000]) (some (0, 1, 3)) (some (0, 6, 3)) (.next ([-4545000000000],
    [6435000000000, 9000000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([-4887000000000,
    9000000000000], [6777000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([-2025000000000],
    [2790000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next ([-5337000000000, 9000000000000],
    [7227000000000]) (some (0, 6, 3)) (some (0, 6, 4)) (.next ([-5670000000000], [7290000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-5400000000000, 9000000000000], [6165000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-1062000000000], [1125000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-3375000000000, 9000000000000], [3375000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.terminal (some (0, 6, 4)) (some (0, 6, 5)) (some (0, 6,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan46Owner5Part0 : FanWitness := (.next ([5250000000000], [348000000000]) (some (5, 1, 2)) (some
    (5, 1, 2)) (.next ([7227000000000], [1773000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([348000000000], [267000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2520000000000],
    [5115000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2172000000000], [4848000000000])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([750000000000], [1770000000000]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([1890000000000, 9000000000000], [5865000000000, 0]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([1542000000000, 9000000000000], [5598000000000, 0]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([1629000000000], [7023000000000]) (some (5, 1, 2)) (some (5, 1, 2))
    (.next ([1362000000000], [7638000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([117000000000, 9000000000000], [7110000000000, -9000000000000]) (some (5, 1, 2)) (some (5, 1,
    5)) (.next ([0, 0], [1890000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-3000000000], [6480000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next ([-348000000000],
    [5598000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1773000000000], [9000000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-267000000000], [615000000000]) (some (0, 2, 5))
    (some (0, 2, 5)) (.next ([-5115000000000], [7635000000000]) (some (0, 2, 5)) (some (0, 2, 5))
    (.next ([-4848000000000], [7020000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-1770000000000], [2520000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5865000000000,
    0], [7755000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5598000000000,
    0], [7140000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7023000000000],
    [8652000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7638000000000], [9000000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7110000000000, 9000000000000], [7227000000000, 0])
    (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2, 5)) (some (0, 2, 5)) (some (0, 2,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan47Owner3Part0 : FanWitness := (.next ([4515000000000], [2973000000000]) (some (4, 0, 1))
    (some (4, 0, 1)) (.next ([2625000000000], [1890000000000]) (some (4, 0, 1)) (some (4, 0, 1))
    (.next ([2790000000000], [2955000000000]) (some (4, 0, 1)) (some (4, 0, 1)) (.next
    ([1890000000000], [2370000000000]) (some (4, 0, 1)) (some (4, 0, 1)) (.next ([2772000000000],
    [4698000000000]) (some (4, 0, 1)) (some (4, 0, 2)) (.next ([2790000000000, 9000000000000],
    [5580000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 5, 2)) (.next ([1890000000000,
    9000000000000], [4995000000000, -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next
    ([1890000000000, 9000000000000], [5598000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next
    ([1287000000000], [5598000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([900000000000],
    [7470000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([0, 9000000000000], [2625000000000,
    -9000000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([0], [5598000000000]) (some (4, 5,
    2)) (some (4, 5, 3)) (.next ([-585000000000], [1485000000000]) (some (0, 5, 3)) (some (0, 5, 3))
    (.next ([-2973000000000], [7488000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-1890000000000], [4515000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2955000000000],
    [5745000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2370000000000], [4260000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-4698000000000], [7470000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-5580000000000, 9000000000000], [8370000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-4995000000000, 9000000000000], [6885000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-5598000000000, 0], [7488000000000, 9000000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([-5598000000000], [6885000000000]) (some (0, 5, 3)) (some (0, 5, 3))
    (.next ([-7470000000000], [8370000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-2625000000000, 9000000000000], [2625000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal
    (some (0, 5, 3)) (some (0, 5, 3)) (some (0, 5, 3)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan47Owner4Part0 : FanWitness := (.next ([765000000000], [2025000000000]) (some (5, 1, 6)) (some
    (5, 1, 6)) (.next ([1620000000000], [5670000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
    ([1260000000000, 9000000000000], [6210000000000, -9000000000000]) (some (5, 1, 6)) (some (5, 1,
    6)) (.next ([765000000000, 9000000000000], [5400000000000, -9000000000000]) (some (5, 1, 6))
    (some (5, 1, 6)) (.next ([0, 9000000000000], [3375000000000, -9000000000000]) (some (5, 1, 6))
    (some (5, 1, 6)) (.next ([0], [4545000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
    ([-630000000000], [8100000000000]) (some (0, 1, 6)) (some (0, 1, 6)) (.next ([-1125000000000],
    [7290000000000]) (some (0, 1, 6)) (some (0, 1, 6)) (.next ([-1170000000000], [6435000000000])
    (some (0, 1, 6)) (some (0, 1, 6)) (.next ([-1890000000000], [5265000000000]) (some (0, 1, 6))
    (some (0, 1, 6)) (.next ([-1512000000000], [3402000000000]) (some (0, 1, 6)) (some (0, 1, 6))
    (.next ([-630000000000], [1323000000000]) (some (0, 1, 6)) (some (0, 1, 6)) (.next
    ([-612000000000], [1125000000000]) (some (0, 1, 6)) (some (0, 1, 6)) (.next ([-810000000000],
    [1305000000000]) (some (0, 1, 6)) (some (0, 1, 6)) (.next ([-5175000000000], [8100000000000])
    (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-4545000000000], [6777000000000]) (some (0, 1, 3))
    (some (0, 6, 3)) (.next ([-2835000000000], [4095000000000]) (some (0, 6, 3)) (some (0, 6, 3))
    (.next ([-4545000000000], [6435000000000, 9000000000000]) (some (0, 6, 3)) (some (0, 6, 3))
    (.next ([-4887000000000, 9000000000000], [6777000000000]) (some (0, 6, 3)) (some (0, 6, 3))
    (.next ([-2025000000000], [2790000000000]) (some (0, 6, 3)) (some (0, 6, 3)) (.next
    ([-5670000000000], [7290000000000]) (some (0, 6, 3)) (some (0, 6, 4)) (.next ([-6210000000000,
    9000000000000], [7470000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-5400000000000,
    9000000000000], [6165000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-3375000000000,
    9000000000000], [3375000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.terminal (some (0, 6, 4))
    (some (0, 6, 5)) (some (0, 6, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan47Owner5Part0 : FanWitness := (.next ([8100000000000], [1530000000000]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([348000000000], [267000000000]) (some (5, 1, 2)) (some (5, 1, 2))
    (.next ([2520000000000], [5115000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([2172000000000], [4848000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([750000000000],
    [1770000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2502000000000], [6780000000000])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1890000000000, 9000000000000], [5865000000000, 0])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2235000000000], [7395000000000]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([1542000000000, 9000000000000], [5598000000000, 0]) (some (5, 1, 2))
    (some (5, 1, 5)) (.next ([360000000000, 9000000000000], [7740000000000, -9000000000000]) (some
    (5, 1, 5)) (some (5, 1, 5)) (.next ([240000000000], [7110000000000]) (some (0, 1, 5)) (some (0,
    1, 5)) (.next ([0, 0], [1890000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-348000000000], [5598000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next ([-1530000000000],
    [9630000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-267000000000], [615000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5115000000000], [7635000000000]) (some (0, 2, 5))
    (some (0, 2, 5)) (.next ([-4848000000000], [7020000000000]) (some (0, 2, 5)) (some (0, 2, 5))
    (.next ([-1770000000000], [2520000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-6780000000000], [9282000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5865000000000,
    0], [7755000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7395000000000],
    [9630000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5598000000000, 0], [7140000000000,
    9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7740000000000, 9000000000000],
    [8100000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7110000000000], [7350000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2, 5)) (some (0, 2, 5)) (some (0, 2,
    5)))))))))))))))))))))))))))

theorem excluded40_0 : ExcludedOn (model40.B 0 ++ [step40.q]) 9000000000000 (model40.caps 0)
    (model40.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 9) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_1 : ExcludedOn (model40.B 1 ++ [step40.q]) 9000000000000 (model40.caps 1)
    (model40.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1260000000000], [45000000000]) (some (5, 1, 2))
      (some (5, 1, 5)) (.next ([3420000000000, 9000000000000], [360000000000, -9000000000000]) (some
      (5, 1, 5)) (some (5, 1, 5)) (.next ([1890000000000, -9000000000000], [360000000000,
      9000000000000]) (some (5, 1, 5)) (some (5, 2, 5)) (.next ([2835000000000], [990000000000])
      (some (5, 2, 5)) (some (5, 2, 5)) (.next ([1890000000000, 9000000000000], [1890000000000,
      9000000000000]) (some (5, 2, 5)) (some (5, 2, 5)) (.next ([3825000000000], [3915000000000])
      (some (5, 2, 5)) (some (5, 2, 5)) (.next ([945000000000, -9000000000000], [990000000000, 0])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([3780000000000], [5220000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([1530000000000], [2250000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([1890000000000, 9000000000000], [4860000000000, -9000000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([900000000000, 9000000000000], [3825000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([0], [1890000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2,
      5)) (.next ([-45000000000], [1305000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-360000000000, 9000000000000], [3780000000000]) (some (0, 2, 5)) (some (1, 2, 5)) (.next
      ([-360000000000, -9000000000000], [2250000000000, 0]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-990000000000], [3825000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-1890000000000,
      -9000000000000], [3780000000000, 18000000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-3915000000000], [7740000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-990000000000,
      0], [1935000000000, -9000000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-5220000000000], [9000000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-2250000000000], [3780000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-4860000000000,
      9000000000000], [6750000000000, 0]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
      ([-3825000000000], [4725000000000, 9000000000000]) (some (1, 2, 5)) (some (1, 2, 5))
      (.terminal (some (1, 2, 5)) (some (1, 2, 5)) (some (1, 2, 5))))))))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded40_2 : ExcludedOn (model40.B 2 ++ [step40.q]) 9000000000000 (model40.caps 2)
    (model40.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_3 : ExcludedOn (model40.B 3 ++ [step40.q]) 9000000000000 (model40.caps 3)
    (model40.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_4 : ExcludedOn (model40.B 4 ++ [step40.q]) 9000000000000 (model40.caps 4)
    (model40.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded40_0
    · exact excluded40_1
    · exact excluded40_2
    · exact excluded40_3
    · exact excluded40_4
    · exact excluded40_5
    · exact excluded40_6
    · exact (hj rfl).elim
    · exact excluded40_8
    · exact excluded40_9
theorem next40 : model40.insert step40 = model41 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded41_0 : ExcludedOn (model41.B 0 ++ [step41.q]) 9000000000000 (model41.caps 0)
    (model41.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 9) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_1 : ExcludedOn (model41.B 1 ++ [step41.q]) 9000000000000 (model41.caps 1)
    (model41.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_2 : ExcludedOn (model41.B 2 ++ [step41.q]) 9000000000000 (model41.caps 2)
    (model41.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_3 : ExcludedOn (model41.B 3 ++ [step41.q]) 9000000000000 (model41.caps 3)
    (model41.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_4 : ExcludedOn (model41.B 4 ++ [step41.q]) 9000000000000 (model41.caps 4)
    (model41.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6165000000000], [1125000000000]) (some (6, 0,
      2)) (some (6, 1, 2)) (.next ([5265000000000], [1170000000000]) (some (6, 1, 2)) (some (6, 1,
      2)) (.next ([3375000000000], [1890000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([1890000000000], [1512000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([513000000000],
      [612000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([2232000000000], [4545000000000])
      (some (6, 1, 2)) (some (6, 1, 3)) (.next ([1890000000000, 9000000000000], [4545000000000])
      (some (6, 1, 3)) (some (6, 1, 3)) fan41Owner4Part0)))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0
      1 100 (by decide +kernel)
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded42_0 : ExcludedOn (model42.B 0 ++ [step42.q]) 9000000000000 (model42.caps 0)
    (model42.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 9) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_1 : ExcludedOn (model42.B 1 ++ [step42.q]) 9000000000000 (model42.caps 1)
    (model42.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_2 : ExcludedOn (model42.B 2 ++ [step42.q]) 9000000000000 (model42.caps 2)
    (model42.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_3 : ExcludedOn (model42.B 3 ++ [step42.q]) 9000000000000 (model42.caps 3)
    (model42.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6885000000000], [1440000000000]) (some (2, 0,
      1)) (some (4, 0, 1)) (.next ([3705000000000], [1440000000000]) (some (4, 0, 1)) (some (4, 0,
      1)) (.next ([1890000000000, 9000000000000], [4995000000000, -9000000000000]) (some (4, 0, 1))
      (some (4, 0, 1)) (.next ([1890000000000, 9000000000000], [5145000000000]) (some (4, 0, 1))
      (some (4, 0, 2)) (.next ([1740000000000], [5145000000000]) (some (4, 0, 2)) (some (4, 0, 2))
      (.next ([0], [5145000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-1440000000000],
      [8325000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-1440000000000], [5145000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-4995000000000, 9000000000000], [6885000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-5145000000000, 0], [7035000000000, 9000000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-5145000000000], [6885000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded42_4 : ExcludedOn (model42.B 4 ++ [step42.q]) 9000000000000 (model42.caps 4)
    (model42.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 6) (den := 9000000000000) (fuel := 12)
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded43_0 : ExcludedOn (model43.B 0 ++ [step43.q]) 9000000000000 (model43.caps 0)
    (model43.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 9) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_1 : ExcludedOn (model43.B 1 ++ [step43.q]) 9000000000000 (model43.caps 1)
    (model43.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_2 : ExcludedOn (model43.B 2 ++ [step43.q]) 9000000000000 (model43.caps 2)
    (model43.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_4 : ExcludedOn (model43.B 4 ++ [step43.q]) 9000000000000 (model43.caps 4)
    (model43.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6165000000000], [1125000000000]) (some (6, 0,
      2)) (some (6, 1, 2)) (.next ([5265000000000], [1170000000000]) (some (6, 1, 2)) (some (6, 1,
      2)) (.next ([3375000000000], [1890000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([1890000000000], [1512000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3402000000000],
      [3375000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([513000000000], [612000000000])
      (some (6, 1, 2)) (some (6, 1, 2)) (.next ([1512000000000], [1863000000000]) (some (6, 1, 2))
      (some (6, 1, 3)) (.next ([3402000000000], [4545000000000]) (some (6, 1, 3)) (some (6, 1, 3))
      (.next ([2277000000000], [3888000000000]) (some (6, 1, 3)) (some (6, 1, 3))
      fan43Owner4Part0)))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([4158000000000], [1440000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([2502000000000], [900000000000]) (some (0, 1, 2)) (some (0, 1,
      2)) (.next ([5598000000000], [3402000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([1062000000000], [6498000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0],
      [6498000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1440000000000], [5598000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-900000000000], [3402000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([-3402000000000], [9000000000000]) (some (0, 1, 2)) (some (0, 3, 2))
      (.next ([-6498000000000], [7560000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded43_9 : ExcludedOn (model43.B 9 ++ [step43.q]) 9000000000000 (model43.caps 9)
    (model43.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked43 : StepValid model43 9000000000000 step43 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded43_0
    · exact excluded43_1
    · exact excluded43_2
    · exact (hj rfl).elim
    · exact excluded43_4
    · exact excluded43_5
    · exact excluded43_6
    · exact excluded43_7
    · exact excluded43_8
    · exact excluded43_9
theorem next43 : model43.insert step43 = model44 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded44_0 : ExcludedOn (model44.B 0 ++ [step44.q]) 9000000000000 (model44.caps 0)
    (model44.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 9) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_1 : ExcludedOn (model44.B 1 ++ [step44.q]) 9000000000000 (model44.caps 1)
    (model44.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_3 : ExcludedOn (model44.B 3 ++ [step44.q]) 9000000000000 (model44.caps 3)
    (model44.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2970000000000], [3915000000000]) (some (2, 0,
      1)) (some (3, 0, 1)) (.next ([2970000000000], [5598000000000]) (some (3, 0, 1)) (some (3, 0,
      4)) (.next ([1890000000000, 9000000000000], [4995000000000, -9000000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([1890000000000, 9000000000000], [5598000000000]) (some (3, 0, 4))
      (some (3, 0, 4)) (.next ([1287000000000], [5598000000000]) (some (3, 0, 4)) (some (3, 0, 4))
      (.next ([0], [5598000000000]) (some (3, 0, 4)) (some (3, 1, 4)) (.next ([-3915000000000],
      [6885000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-5598000000000], [8568000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-4995000000000, 9000000000000], [6885000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-5598000000000, 0], [7488000000000, 9000000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-5598000000000], [6885000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.terminal (some (0, 1, 4)) (some (0, 1, 2)) (some (0, 1, 4)))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded44_4 : ExcludedOn (model44.B 4 ++ [step44.q]) 9000000000000 (model44.caps 4)
    (model44.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_5 : ExcludedOn (model44.B 5 ++ [step44.q]) 9000000000000 (model44.caps 5)
    (model44.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded44_0
    · exact excluded44_1
    · exact (hj rfl).elim
    · exact excluded44_3
    · exact excluded44_4
    · exact excluded44_5
    · exact excluded44_6
    · exact excluded44_7
    · exact excluded44_8
    · exact excluded44_9
theorem next44 : model44.insert step44 = model45 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded45_0 : ExcludedOn (model45.B 0 ++ [step45.q]) 9000000000000 (model45.caps 0)
    (model45.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 9) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_1 : ExcludedOn (model45.B 1 ++ [step45.q]) 9000000000000 (model45.caps 1)
    (model45.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_2 : ExcludedOn (model45.B 2 ++ [step45.q]) 9000000000000 (model45.caps 2)
    (model45.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1095000000000], [16500000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([6375000000000, 9000000000000], [735000000000, -9000000000000]) (some
      (0, 5, 3)) (some (0, 5, 3)) (.next ([2250000000000], [345000000000]) (some (0, 5, 3)) (some
      (0, 5, 3)) fan45Owner2Part0)))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded45_4 : ExcludedOn (model45.B 4 ++ [step45.q]) 9000000000000 (model45.caps 4)
    (model45.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded46_1 : ExcludedOn (model46.B 1 ++ [step46.q]) 9000000000000 (model46.caps 1)
    (model46.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_2 : ExcludedOn (model46.B 2 ++ [step46.q]) 9000000000000 (model46.caps 2)
    (model46.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_3 : ExcludedOn (model46.B 3 ++ [step46.q]) 9000000000000 (model46.caps 3)
    (model46.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1773000000000], [342000000000]) (some (3, 0, 5))
      (some (4, 0, 5)) fan46Owner3Part0)) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded46_4 : ExcludedOn (model46.B 4 ++ [step46.q]) 9000000000000 (model46.caps 4)
    (model46.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6165000000000], [1125000000000]) (some (5, 0,
      6)) (some (5, 1, 6)) (.next ([5265000000000], [1170000000000]) (some (5, 1, 6)) (some (5, 1,
      6)) (.next ([3375000000000], [1890000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([1890000000000], [1512000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1890000000000],
      [1962000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([513000000000], [612000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([2682000000000], [4545000000000]) (some (5, 1, 6))
      (some (5, 1, 6)) (.next ([2232000000000], [4545000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      (.next ([1890000000000, 9000000000000], [4545000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      fan46Owner4Part0)))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel)
      0 1 100 (by decide +kernel)
  certify_fan

theorem excluded46_5 : ExcludedOn (model46.B 5 ++ [step46.q]) 9000000000000 (model46.caps 5)
    (model46.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6477000000000], [3000000000]) (some (5, 0, 2))
      (some (5, 1, 2)) fan46Owner5Part0)) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded46_6 : ExcludedOn (model46.B 6 ++ [step46.q]) 9000000000000 (model46.caps 6)
    (model46.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_7 : ExcludedOn (model46.B 7 ++ [step46.q]) 9000000000000 (model46.caps 7)
    (model46.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded46_1
    · exact excluded46_2
    · exact excluded46_3
    · exact excluded46_4
    · exact excluded46_5
    · exact excluded46_6
    · exact excluded46_7
    · exact excluded46_8
    · exact excluded46_9
theorem next46 : model46.insert step46 = model47 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded47_1 : ExcludedOn (model47.B 1 ++ [step47.q]) 9000000000000 (model47.caps 1)
    (model47.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_2 : ExcludedOn (model47.B 2 ++ [step47.q]) 9000000000000 (model47.caps 2)
    (model47.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 4 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_3 : ExcludedOn (model47.B 3 ++ [step47.q]) 9000000000000 (model47.caps 3)
    (model47.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([900000000000], [585000000000]) (some (3, 0, 5))
      (some (4, 0, 5)) fan47Owner3Part0)) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded47_4 : ExcludedOn (model47.B 4 ++ [step47.q]) 9000000000000 (model47.caps 4)
    (model47.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7470000000000], [630000000000]) (some (5, 0, 6))
      (some (5, 1, 6)) (.next ([6165000000000], [1125000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      (.next ([5265000000000], [1170000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([3375000000000], [1890000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1890000000000],
      [1512000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([693000000000], [630000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([513000000000], [612000000000]) (some (5, 1, 6))
      (some (5, 1, 6)) (.next ([495000000000], [810000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      (.next ([2925000000000], [5175000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
      ([2232000000000], [4545000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1260000000000],
      [2835000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1890000000000, 9000000000000],
      [4545000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1890000000000, 9000000000000],
      [4887000000000, -9000000000000]) (some (5, 1, 6)) (some (5, 1, 6))
      fan47Owner4Part0)))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded47_5 : ExcludedOn (model47.B 5 ++ [step47.q]) 9000000000000 (model47.caps 5)
    (model47.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5250000000000], [348000000000]) (some (5, 0, 2))
      (some (5, 1, 2)) fan47Owner5Part0)) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded47_6 : ExcludedOn (model47.B 6 ++ [step47.q]) 9000000000000 (model47.caps 6)
    (model47.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_7 : ExcludedOn (model47.B 7 ++ [step47.q]) 9000000000000 (model47.caps 7)
    (model47.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded47_1
    · exact excluded47_2
    · exact excluded47_3
    · exact excluded47_4
    · exact excluded47_5
    · exact excluded47_6
    · exact excluded47_7
    · exact excluded47_8
    · exact excluded47_9
theorem next47 : model47.insert step47 = model48 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

end Sext210000220000
end ConwaySoifer.Simplified.Certificates
