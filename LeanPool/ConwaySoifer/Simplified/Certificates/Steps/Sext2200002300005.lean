/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext220000230000

/-!
# Sext 220000 230000 5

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

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan41Owner3Part0 : FanWitness := (.next ([114000000000], [5436000000000]) (some (6, 1, 7)) (some
    (6, 1, 7)) (.next ([0], [5145000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([-165000000000], [4875000000000]) (some (0, 1, 7)) (some (0, 2, 7)) (.next ([-270000000000],
    [4485000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-645000000000], [4695000000000])
    (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-561000000000], [3276000000000]) (some (0, 2, 7))
    (some (0, 2, 7)) (.next ([-936000000000], [3486000000000]) (some (0, 2, 7)) (some (0, 2, 7))
    (.next ([-1500000000000], [5436000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
    ([-1956000000000, 9000000000000], [5436000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
    ([-165000000000], [375000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-2235000000000,
    9000000000000], [4875000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-2070000000000,
    9000000000000], [4500000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-5145000000000],
    [9195000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-561000000000], [840000000000])
    (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-5436000000000], [7986000000000]) (some (0, 2, 7))
    (some (0, 3, 7)) (.next ([-5145000000000, 0], [7125000000000, 9000000000000]) (some (0, 3, 7))
    (some (0, 3, 7)) (.next ([-3936000000000], [5436000000000]) (some (0, 3, 7)) (some (0, 3, 7))
    (.next ([-1209000000000], [1500000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next
    ([-4215000000000], [4875000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-936000000000],
    [1050000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-4050000000000], [4500000000000])
    (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-5436000000000, 0], [5916000000000, 9000000000000])
    (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-3645000000000], [3936000000000]) (some (0, 3, 7))
    (some (0, 3, 7)) (.next ([-5436000000000], [5550000000000]) (some (0, 3, 7)) (some (0, 3, 7))
    (.terminal (some (0, 3, 7)) (some (0, 3, 5)) (some (0, 3, 7)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan44Owner1Part0 : FanWitness := (.next ([1080000000000, -9000000000000], [750000000000, 0])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([990000000000, -9000000000000], [855000000000, 0])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([4875000000000], [4785000000000]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) (some
    (5, 1, 2)) (some (5, 1, 2)) (.next ([2895000000000, -9000000000000], [4785000000000, 0]) (some
    (5, 1, 2)) (some (5, 1, 2)) (.next ([1905000000000], [3930000000000]) (some (5, 1, 2)) (some (5,
    1, 2)) (.next ([1815000000000], [4035000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([1230000000000, 9000000000000], [3810000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([1125000000000, 9000000000000], [3825000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([15000000000], [90000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([0], [1980000000000,
    9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([-750000000000], [3810000000000])
    (some (5, 1, 2)) (some (5, 1, 3)) (.next ([-855000000000], [3825000000000]) (some (5, 1, 3))
    (some (5, 1, 3)) (.next ([-2805000000000, 9000000000000], [9660000000000]) (some (5, 1, 3))
    (some (5, 1, 3)) (.next ([-750000000000, 0], [1830000000000, -9000000000000]) (some (5, 1, 3))
    (some (5, 1, 3)) (.next ([-855000000000, 0], [1845000000000, -9000000000000]) (some (5, 1, 3))
    (some (5, 1, 4)) (.next ([-4785000000000], [9660000000000]) (some (5, 1, 4)) (some (5, 1, 4))
    (.next ([-1980000000000, -9000000000000], [3960000000000, 18000000000000]) (some (5, 1, 4))
    (some (5, 1, 4)) (.next ([-4785000000000, 0], [7680000000000, -9000000000000]) (some (5, 1, 4))
    (some (5, 1, 4)) (.next ([-3930000000000], [5835000000000]) (some (5, 1, 4)) (some (5, 1, 4))
    (.next ([-4035000000000], [5850000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
    ([-3810000000000], [5040000000000, 9000000000000]) (some (5, 1, 4)) (some (5, 1, 5)) (.next
    ([-3825000000000], [4950000000000, 9000000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next
    ([-90000000000], [105000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.terminal (some (5, 1, 5))
    (some (5, 1, 5)) (some (5, 1, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan44Owner3Part0 : FanWitness := (.next ([-186000000000], [3726000000000]) (some (0, 2, 7))
    (some (0, 2, 7)) (.next ([-111000000000], [1125000000000]) (some (0, 2, 7)) (some (0, 2, 7))
    (.next ([-1020000000000], [9360000000000]) (some (0, 2, 7)) (some (0, 3, 7)) (.next
    ([-186000000000], [1290000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-1311000000000],
    [8151000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-1311000000000], [5715000000000])
    (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-1125000000000], [4425000000000]) (some (0, 3, 7))
    (some (0, 3, 7)) (.next ([-1200000000000], [4590000000000]) (some (0, 3, 7)) (some (0, 3, 7))
    (.next ([-1500000000000], [5436000000000]) (some (0, 3, 7)) (some (0, 7, 7)) (.next
    ([-2235000000000, 9000000000000], [6360000000000, -9000000000000]) (some (0, 7, 7)) (some (0, 7,
    7)) (.next ([-1956000000000, 9000000000000], [5436000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-75000000000], [165000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next
    ([-4215000000000], [8340000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-2970000000000,
    9000000000000], [5325000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-3060000000000,
    9000000000000], [5250000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-5145000000000, 0],
    [7125000000000, 9000000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-3936000000000],
    [5436000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-1209000000000], [1500000000000])
    (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-5436000000000, 0], [5916000000000, 9000000000000])
    (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-3645000000000], [3936000000000]) (some (0, 7, 5))
    (some (0, 7, 5)) (.next ([-4950000000000], [5325000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-5040000000000], [5250000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next
    ([-4770000000000], [4950000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-4935000000000],
    [5040000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.terminal (some (0, 7, 5)) (some (0, 7, 5))
    (some (0, 7, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan44Owner3Part1 : FanWitness := (.next ([8340000000000], [1020000000000]) (some (6, 0, 7))
    (some (6, 0, 7)) (.next ([1104000000000], [186000000000]) (some (6, 0, 7)) (some (6, 0, 7))
    (.next ([6840000000000], [1311000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next
    ([4404000000000], [1311000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([3300000000000],
    [1125000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([3390000000000], [1200000000000])
    (some (6, 0, 7)) (some (6, 0, 7)) (.next ([3936000000000], [1500000000000]) (some (6, 0, 7))
    (some (6, 0, 7)) (.next ([4125000000000, 0], [2235000000000, -9000000000000]) (some (6, 0, 7))
    (some (6, 0, 7)) (.next ([3480000000000, 9000000000000], [1956000000000, -9000000000000]) (some
    (6, 0, 7)) (some (6, 0, 7)) (.next ([90000000000], [75000000000]) (some (6, 0, 7)) (some (6, 0,
    7)) (.next ([4125000000000], [4215000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next
    ([2355000000000, 9000000000000], [2970000000000, -9000000000000]) (some (6, 0, 7)) (some (6, 0,
    7)) (.next ([2190000000000, 9000000000000], [3060000000000, -9000000000000]) (some (6, 0, 7))
    (some (6, 0, 7)) (.next ([1980000000000, 9000000000000], [5145000000000]) (some (6, 0, 7)) (some
    (6, 0, 7)) (.next ([1500000000000], [3936000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next
    ([291000000000], [1209000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([480000000000,
    9000000000000], [5436000000000]) (some (6, 0, 7)) (some (6, 1, 7)) (.next ([291000000000],
    [3645000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([375000000000], [4950000000000])
    (some (6, 1, 7)) (some (6, 1, 7)) (.next ([210000000000], [5040000000000]) (some (6, 1, 7))
    (some (6, 1, 7)) (.next ([180000000000], [4770000000000]) (some (6, 1, 7)) (some (6, 1, 7))
    (.next ([105000000000], [4935000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([0],
    [5145000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([-111000000000], [3561000000000])
    (some (0, 1, 7)) (some (0, 2, 7)) fan44Owner3Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan45Owner1Part0 : FanWitness := (.next ([2970000000000], [855000000000]) (some (4, 5, 2)) (some
    (4, 5, 2)) (.next ([1080000000000, -9000000000000], [750000000000, 0]) (some (4, 5, 2)) (some
    (4, 5, 2)) (.next ([990000000000, -9000000000000], [855000000000, 0]) (some (4, 5, 2)) (some (4,
    5, 2)) (.next ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) (some (4, 5, 2))
    (some (4, 5, 2)) (.next ([2625000000000], [3456000000000, -9000000000000]) (some (4, 5, 2))
    (some (4, 5, 2)) (.next ([2625000000000], [5436000000000]) (some (4, 5, 2)) (some (4, 5, 2))
    (.next ([1230000000000, 9000000000000], [3810000000000]) (some (4, 5, 2)) (some (4, 5, 2))
    (.next ([1125000000000, 9000000000000], [3825000000000]) (some (4, 5, 2)) (some (4, 5, 2))
    (.next ([15000000000], [90000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([645000000000,
    -9000000000000], [7416000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([0],
    [1980000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([-1185000000000],
    [8496000000000]) (some (0, 5, 2)) none (.next ([-1200000000000], [8406000000000]) none none
    (.next ([-750000000000], [3810000000000]) none none (.next ([-855000000000], [3825000000000])
    none none (.next ([-750000000000, 0], [1830000000000, -9000000000000]) none none (.next
    ([-855000000000, 0], [1845000000000, -9000000000000]) none none (.next ([-1980000000000,
    -9000000000000], [3960000000000, 18000000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next
    ([-3456000000000, 9000000000000], [6081000000000, -9000000000000]) (some (5, 5, 4)) (some (5, 5,
    4)) (.next ([-5436000000000], [8061000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
    ([-3810000000000], [5040000000000, 9000000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
    ([-3825000000000], [4950000000000, 9000000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
    ([-90000000000], [105000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-7416000000000,
    -9000000000000], [8061000000000, 0]) (some (5, 1, 4)) (some (5, 1, 4)) (.terminal (some (5, 1,
    4)) (some (5, 1, 4)) (some (5, 1, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan46Owner1Part0 : FanWitness := (.next ([2970000000000], [855000000000]) (some (4, 5, 2)) (some
    (4, 5, 2)) (.next ([1080000000000, -9000000000000], [750000000000, 0]) (some (4, 5, 2)) (some
    (4, 5, 2)) (.next ([990000000000, -9000000000000], [855000000000, 0]) (some (4, 5, 2)) (some (4,
    5, 2)) (.next ([1980000000000, 9000000000000], [1980000000000, 9000000000000]) (some (4, 5, 2))
    (some (4, 5, 2)) (.next ([2625000000000], [3315000000000, -9000000000000]) (some (4, 5, 2))
    (some (4, 5, 2)) (.next ([2625000000000], [5295000000000]) (some (4, 5, 2)) (some (4, 5, 2))
    (.next ([1230000000000, 9000000000000], [3810000000000]) (some (4, 5, 2)) (some (4, 5, 2))
    (.next ([1125000000000, 9000000000000], [3825000000000]) (some (4, 5, 2)) (some (4, 5, 2))
    (.next ([15000000000], [90000000000]) (some (4, 5, 2)) (some (4, 5, 2)) (.next ([645000000000,
    -9000000000000], [7275000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([0],
    [1980000000000, 9000000000000]) (some (0, 5, 2)) (some (0, 5, 2)) (.next ([-1185000000000],
    [8355000000000]) (some (0, 5, 2)) none (.next ([-1200000000000], [8265000000000]) none none
    (.next ([-750000000000], [3810000000000]) none none (.next ([-855000000000], [3825000000000])
    none none (.next ([-750000000000, 0], [1830000000000, -9000000000000]) none none (.next
    ([-855000000000, 0], [1845000000000, -9000000000000]) none none (.next ([-1980000000000,
    -9000000000000], [3960000000000, 18000000000000]) none none (.next ([-3315000000000,
    9000000000000], [5940000000000, -9000000000000]) none none (.next ([-5295000000000],
    [7920000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-3810000000000], [5040000000000,
    9000000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-3825000000000], [4950000000000,
    9000000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-90000000000], [105000000000]) (some
    (5, 1, 4)) (some (5, 1, 4)) (.next ([-7275000000000, -9000000000000], [7920000000000, 0]) (some
    (5, 1, 4)) (some (5, 1, 4)) (.terminal (some (5, 1, 4)) (some (5, 1, 4)) (some (5, 1,
    4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan47Owner3Part0 : FanWitness := (.next ([-111000000000], [3561000000000]) (some (0, 7, 5))
    (some (0, 7, 5)) (.next ([-186000000000], [3726000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-645000000000, 9000000000000], [7020000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-111000000000], [1125000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next
    ([-186000000000], [1290000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-1500000000000],
    [5436000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-750000000000], [2625000000000])
    (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-1956000000000, 9000000000000], [5436000000000])
    (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-2625000000000], [7020000000000]) (some (0, 7, 5))
    (some (0, 7, 5)) (.next ([-1695000000000], [4020000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-1770000000000], [4185000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next
    ([-75000000000], [165000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-1584000000000],
    [2895000000000]) (some (0, 3, 5)) (some (0, 4, 5)) (.next ([-3060000000000, 9000000000000],
    [5250000000000]) (some (0, 4, 5)) (some (0, 4, 5)) (.next ([-1125000000000], [1584000000000])
    (some (0, 4, 5)) (some (0, 4, 5)) (.next ([-5145000000000, 0], [7125000000000, 9000000000000])
    (some (0, 4, 5)) (some (0, 4, 5)) (.next ([-3936000000000], [5436000000000]) (some (0, 4, 5))
    (some (0, 4, 5)) (.next ([-1209000000000], [1500000000000]) (some (0, 4, 5)) (some (0, 4, 5))
    (.next ([-5436000000000, 0], [5916000000000, 9000000000000]) (some (0, 4, 5)) (some (0, 4, 5))
    (.next ([-3645000000000], [3936000000000]) (some (0, 4, 5)) (some (0, 4, 5)) (.next
    ([-4950000000000], [5325000000000]) (some (0, 4, 5)) (some (0, 4, 5)) (.next ([-5040000000000],
    [5250000000000]) (some (0, 4, 5)) (some (0, 4, 5)) (.next ([-4770000000000], [4950000000000])
    (some (0, 4, 5)) (some (0, 4, 5)) (.next ([-4935000000000], [5040000000000]) (some (0, 4, 5))
    (some (0, 4, 5)) (.terminal (some (0, 4, 5)) (some (0, 4, 5)) (some (0, 4,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan47Owner3Part1 : FanWitness := (.next ([3540000000000], [186000000000]) (some (6, 0, 4)) (some
    (6, 0, 4)) (.next ([6375000000000, 9000000000000], [645000000000, -9000000000000]) (some (6, 0,
    4)) (some (6, 0, 4)) (.next ([1014000000000], [111000000000]) (some (6, 0, 4)) (some (6, 0, 4))
    (.next ([1104000000000], [186000000000]) (some (6, 0, 4)) (some (6, 0, 4)) (.next
    ([3936000000000], [1500000000000]) (some (6, 0, 4)) (some (6, 0, 4)) (.next ([1875000000000],
    [750000000000]) (some (6, 0, 4)) (some (6, 0, 4)) (.next ([3480000000000, 9000000000000],
    [1956000000000, -9000000000000]) (some (6, 0, 4)) (some (6, 7, 4)) (.next ([4395000000000],
    [2625000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next ([2325000000000], [1695000000000])
    (some (6, 7, 4)) (some (6, 7, 4)) (.next ([2415000000000], [1770000000000]) (some (6, 7, 4))
    (some (6, 7, 4)) (.next ([90000000000], [75000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next
    ([1311000000000], [1584000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next ([2190000000000,
    9000000000000], [3060000000000, -9000000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next
    ([459000000000], [1125000000000]) (some (6, 7, 4)) (some (6, 7, 5)) (.next ([1980000000000,
    9000000000000], [5145000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([1500000000000],
    [3936000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([291000000000], [1209000000000])
    (some (6, 7, 5)) (some (6, 7, 5)) (.next ([480000000000, 9000000000000], [5436000000000]) (some
    (6, 7, 5)) (some (6, 7, 5)) (.next ([291000000000], [3645000000000]) (some (6, 7, 5)) (some (6,
    7, 5)) (.next ([375000000000], [4950000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next
    ([210000000000], [5040000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([180000000000],
    [4770000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([105000000000], [4935000000000])
    (some (6, 7, 5)) (some (6, 7, 5)) (.next ([0], [5145000000000]) (some (6, 7, 5)) (some (6, 7,
    5)) fan47Owner3Part0))))))))))))))))))))))))

theorem excluded40_0 : ExcludedOn (model40.B 0 ++ [step40.q]) 9000000000000 (model40.caps 0)
    (model40.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 4 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_1 : ExcludedOn (model40.B 1 ++ [step40.q]) 9000000000000 (model40.caps 1)
    (model40.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_2 : ExcludedOn (model40.B 2 ++ [step40.q]) 9000000000000 (model40.caps 2)
    (model40.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_4 : ExcludedOn (model40.B 4 ++ [step40.q]) 9000000000000 (model40.caps 4)
    (model40.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7500000000000], [474000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([3936000000000], [1584000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([2250000000000], [1500000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([3936000000000], [3564000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next
      ([2166000000000, 9000000000000], [3270000000000, -9000000000000]) (some (3, 1, 4)) (some (3,
      1, 4)) (.next ([1980000000000, 9000000000000], [4410000000000]) (some (3, 1, 4)) (some (3, 1,
      4)) (.next ([1026000000000], [4224000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([186000000000], [5250000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [4410000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-474000000000], [7974000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1584000000000, 9000000000000], [5520000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1500000000000], [3750000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3564000000000], [7500000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-3270000000000, 9000000000000], [5436000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-4410000000000], [6390000000000, 9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-4224000000000], [5250000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([-5250000000000], [5436000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.terminal (some
      (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))))) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact (hj rfl).elim
    · exact excluded40_4
    · exact excluded40_5
    · exact excluded40_6
    · exact excluded40_7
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
  refine exclude_checkpoint (.pair 2 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_1 : ExcludedOn (model41.B 1 ++ [step41.q]) 9000000000000 (model41.caps 1)
    (model41.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_3 : ExcludedOn (model41.B 3 ++ [step41.q]) 9000000000000 (model41.caps 3)
    (model41.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4710000000000], [165000000000]) (some (5, 0, 3))
      (some (6, 0, 3)) (.next ([4215000000000], [270000000000]) (some (6, 0, 3)) (some (6, 0, 7))
      (.next ([4050000000000], [645000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next
      ([2715000000000], [561000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([2550000000000],
      [936000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([3936000000000], [1500000000000])
      (some (6, 0, 7)) (some (6, 0, 7)) (.next ([3480000000000, 9000000000000], [1956000000000,
      -9000000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([210000000000], [165000000000])
      (some (6, 0, 7)) (some (6, 0, 7)) (.next ([2640000000000, 9000000000000], [2235000000000,
      -9000000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([2430000000000, 9000000000000],
      [2070000000000, -9000000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([4050000000000],
      [5145000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next ([279000000000], [561000000000])
      (some (6, 0, 7)) (some (6, 0, 7)) (.next ([2550000000000], [5436000000000]) (some (6, 0, 7))
      (some (6, 0, 7)) (.next ([1980000000000, 9000000000000], [5145000000000]) (some (6, 0, 7))
      (some (6, 0, 7)) (.next ([1500000000000], [3936000000000]) (some (6, 0, 7)) (some (6, 0, 7))
      (.next ([291000000000], [1209000000000]) (some (6, 0, 7)) (some (6, 0, 7)) (.next
      ([660000000000], [4215000000000]) (some (6, 0, 7)) (some (6, 1, 7)) (.next ([114000000000],
      [936000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([450000000000], [4050000000000])
      (some (6, 1, 7)) (some (6, 1, 7)) (.next ([480000000000, 9000000000000], [5436000000000])
      (some (6, 1, 7)) (some (6, 1, 7)) (.next ([291000000000], [3645000000000]) (some (6, 1, 7))
      (some (6, 1, 7)) fan41Owner3Part0)))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded41_4 : ExcludedOn (model41.B 4 ++ [step41.q]) 9000000000000 (model41.caps 4)
    (model41.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_8 : ExcludedOn (model41.B 8 ++ [step41.q]) 9000000000000 (model41.caps 8)
    (model41.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded41_3
    · exact excluded41_4
    · exact excluded41_5
    · exact excluded41_6
    · exact excluded41_7
    · exact excluded41_8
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
  refine exclude_checkpoint (.pair 4 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_1 : ExcludedOn (model42.B 1 ++ [step42.q]) 9000000000000 (model42.caps 1)
    (model42.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_2 : ExcludedOn (model42.B 2 ++ [step42.q]) 9000000000000 (model42.caps 2)
    (model42.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4425000000000], [900000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([3675000000000], [900000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([3675000000000], [1650000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([6030000000000, 9000000000000], [3345000000000, -9000000000000]) (some (0, 4, 2)) (some (0,
      4, 2)) (.next ([2355000000000, 9000000000000], [1695000000000, -9000000000000]) (some (0, 4,
      2)) (some (0, 4, 2)) (.next ([4050000000000], [5325000000000]) (some (0, 4, 2)) (some (0, 4,
      2)) (.next ([1980000000000, 9000000000000], [4950000000000, 0]) (some (0, 4, 2)) (some (0, 4,
      2)) (.next ([375000000000], [3675000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0],
      [4950000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-900000000000], [5325000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-900000000000], [4575000000000]) (some (0, 4, 3))
      (some (4, 4, 3)) (.next ([-1650000000000], [5325000000000]) (some (4, 4, 3)) (some (4, 4, 3))
      (.next ([-3345000000000, 9000000000000], [9375000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-1695000000000, 9000000000000], [4050000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-5325000000000], [9375000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next
      ([-4950000000000, 0], [6930000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-3675000000000], [4050000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.terminal (some (4, 2,
      3)) (some (4, 2, 0)) (some (4, 2, 3))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded42_4 : ExcludedOn (model42.B 4 ++ [step42.q]) 9000000000000 (model42.caps 4)
    (model42.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3375000000000], [486000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([4950000000000], [1695000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 4)) (.next ([4950000000000], [3675000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([2166000000000, 9000000000000], [3270000000000, -9000000000000]) (some (3, 1, 4))
      (some (3, 1, 4)) (.next ([1980000000000, 9000000000000], [4410000000000]) (some (3, 1, 4))
      (some (3, 1, 4)) (.next ([1026000000000], [4224000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([540000000000], [8085000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([186000000000], [5250000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [4410000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-486000000000], [3861000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1695000000000, 9000000000000], [6645000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3675000000000], [8625000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3270000000000, 9000000000000], [5436000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-4410000000000], [6390000000000, 9000000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-4224000000000], [5250000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-8085000000000], [8625000000000]) (some (0, 1, 4)) (some (0, 2, 4))
      (.next ([-5250000000000], [5436000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some
      (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))))) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_8 : ExcludedOn (model42.B 8 ++ [step42.q]) 9000000000000 (model42.caps 8)
    (model42.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded42_4
    · exact excluded42_5
    · exact excluded42_6
    · exact excluded42_7
    · exact excluded42_8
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
  refine exclude_checkpoint (.pair 4 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_1 : ExcludedOn (model43.B 1 ++ [step43.q]) 9000000000000 (model43.caps 1)
    (model43.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_2 : ExcludedOn (model43.B 2 ++ [step43.q]) 9000000000000 (model43.caps 2)
    (model43.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4260000000000], [990000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([3675000000000], [900000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([3585000000000], [1575000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([5940000000000, 9000000000000], [3270000000000, -9000000000000]) (some (0, 4, 2)) (some (0,
      4, 2)) (.next ([2355000000000, 9000000000000], [1695000000000, -9000000000000]) (some (0, 4,
      2)) (some (0, 4, 2)) (.next ([3960000000000], [5250000000000]) (some (0, 4, 2)) (some (0, 4,
      2)) (.next ([1980000000000, 9000000000000], [4950000000000, 0]) (some (0, 4, 2)) (some (0, 4,
      2)) (.next ([375000000000], [3675000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0],
      [4950000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-990000000000], [5250000000000])
      (some (0, 4, 2)) (some (0, 4, 3)) (.next ([-900000000000], [4575000000000]) (some (0, 4, 3))
      (some (4, 4, 3)) (.next ([-1575000000000], [5160000000000]) (some (4, 4, 3)) (some (4, 4, 3))
      (.next ([-3270000000000, 9000000000000], [9210000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-1695000000000, 9000000000000], [4050000000000, 0]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([-5250000000000], [9210000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next
      ([-4950000000000, 0], [6930000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-3675000000000], [4050000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.terminal (some (4, 2,
      3)) (some (4, 2, 0)) (some (4, 2, 3))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded43_4 : ExcludedOn (model43.B 4 ++ [step43.q]) 9000000000000 (model43.caps 4)
    (model43.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3540000000000], [396000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([5040000000000], [1770000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 4)) (.next ([5040000000000], [3750000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([2166000000000, 9000000000000], [3270000000000, -9000000000000]) (some (3, 1, 4))
      (some (3, 1, 4)) (.next ([1980000000000, 9000000000000], [4410000000000]) (some (3, 1, 4))
      (some (3, 1, 4)) (.next ([1026000000000], [4224000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([630000000000], [8160000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next
      ([186000000000], [5250000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0],
      [4410000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-396000000000], [3936000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1770000000000, 9000000000000], [6810000000000,
      -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3750000000000], [8790000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-3270000000000, 9000000000000], [5436000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-4410000000000], [6390000000000, 9000000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-4224000000000], [5250000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-8160000000000], [8790000000000]) (some (0, 1, 4)) (some (0, 2, 4))
      (.next ([-5250000000000], [5436000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some
      (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))))) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_8 : ExcludedOn (model43.B 8 ++ [step43.q]) 9000000000000 (model43.caps 8)
    (model43.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  refine exclude_checkpoint (.pair 4 14) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_1 : ExcludedOn (model44.B 1 ++ [step44.q]) 9000000000000 (model44.caps 1)
    (model44.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3060000000000], [750000000000]) (some (5, 5, 1))
      (some (5, 5, 2)) (.next ([2970000000000], [855000000000]) (some (5, 5, 2)) (some (5, 5, 2))
      (.next ([6855000000000, 9000000000000], [2805000000000, -9000000000000]) (some (5, 5, 2))
      (some (5, 5, 2)) fan44Owner1Part0)))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded44_3 : ExcludedOn (model44.B 3 ++ [step44.q]) 9000000000000 (model44.caps 3)
    (model44.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3450000000000], [111000000000]) (some (5, 0, 7))
      (some (6, 0, 7)) (.next ([3540000000000], [186000000000]) (some (6, 0, 7)) (some (6, 0, 7))
      (.next ([1014000000000], [111000000000]) (some (6, 0, 7)) (some (6, 0, 7))
      fan44Owner3Part1))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded44_4 : ExcludedOn (model44.B 4 ++ [step44.q]) 9000000000000 (model44.caps 4)
    (model44.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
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

theorem excluded45_1 : ExcludedOn (model45.B 1 ++ [step45.q]) 9000000000000 (model45.caps 1)
    (model45.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7311000000000], [1185000000000]) (some (4, 5,
      1)) (some (4, 5, 2)) (.next ([7206000000000], [1200000000000]) (some (4, 5, 2)) (some (4, 5,
      2)) (.next ([3060000000000], [750000000000]) (some (4, 5, 2)) (some (4, 5, 2))
      fan45Owner1Part0)))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded45_2 : ExcludedOn (model45.B 2 ++ [step45.q]) 9000000000000 (model45.caps 2)
    (model45.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_3 : ExcludedOn (model45.B 3 ++ [step45.q]) 9000000000000 (model45.caps 3)
    (model45.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_4 : ExcludedOn (model45.B 4 ++ [step45.q]) 9000000000000 (model45.caps 4)
    (model45.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_5 : ExcludedOn (model45.B 5 ++ [step45.q]) 9000000000000 (model45.caps 5)
    (model45.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_6 : ExcludedOn (model45.B 6 ++ [step45.q]) 9000000000000 (model45.caps 6)
    (model45.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2919000000000, 9000000000000], [645000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2625000000000], [3456000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([939000000000], [2625000000000])
      (some (2, 0, 2)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000], [7020000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [1980000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-645000000000, 9000000000000],
      [3564000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-3456000000000, 9000000000000],
      [6081000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2625000000000],
      [3564000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-7020000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded45_7 : ExcludedOn (model45.B 7 ++ [step45.q]) 9000000000000 (model45.caps 7)
    (model45.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded45_1
    · exact excluded45_2
    · exact excluded45_3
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
  apply ExclusionHint.sound (.witnessedFan (.next ([7170000000000], [1185000000000]) (some (4, 5,
      1)) (some (4, 5, 2)) (.next ([7065000000000], [1200000000000]) (some (4, 5, 2)) (some (4, 5,
      2)) (.next ([3060000000000], [750000000000]) (some (4, 5, 2)) (some (4, 5, 2))
      fan46Owner1Part0)))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0
      1 100 (by decide +kernel)
  certify_fan

theorem excluded46_2 : ExcludedOn (model46.B 2 ++ [step46.q]) 9000000000000 (model46.caps 2)
    (model46.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_3 : ExcludedOn (model46.B 3 ++ [step46.q]) 9000000000000 (model46.caps 3)
    (model46.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_4 : ExcludedOn (model46.B 4 ++ [step46.q]) 9000000000000 (model46.caps 4)
    (model46.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_5 : ExcludedOn (model46.B 5 ++ [step46.q]) 9000000000000 (model46.caps 5)
    (model46.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_6 : ExcludedOn (model46.B 6 ++ [step46.q]) 9000000000000 (model46.caps 6)
    (model46.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3060000000000, 9000000000000], [645000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2625000000000], [3315000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([1080000000000], [2625000000000])
      (some (2, 0, 2)) (some (3, 0, 2)) (.next ([1980000000000, 9000000000000], [7020000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [1980000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-645000000000, 9000000000000],
      [3705000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-3315000000000, 9000000000000],
      [5940000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2625000000000],
      [3705000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-7020000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded46_7 : ExcludedOn (model46.B 7 ++ [step46.q]) 9000000000000 (model46.caps 7)
    (model46.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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

theorem excluded47_0 : ExcludedOn (model47.B 0 ++ [step47.q]) 9000000000000 (model47.caps 0)
    (model47.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 4 15) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_1 : ExcludedOn (model47.B 1 ++ [step47.q]) 9000000000000 (model47.caps 1)
    (model47.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_2 : ExcludedOn (model47.B 2 ++ [step47.q]) 9000000000000 (model47.caps 2)
    (model47.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_3 : ExcludedOn (model47.B 3 ++ [step47.q]) 9000000000000 (model47.caps 3)
    (model47.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3450000000000], [111000000000]) (some (5, 0, 4))
      (some (6, 0, 4)) fan47Owner3Part1)) (den
      := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded47_0
    · exact excluded47_1
    · exact excluded47_2
    · exact excluded47_3
    · exact (hj rfl).elim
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

end Sext220000230000
end ConwaySoifer.Simplified.Certificates
