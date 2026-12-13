/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext190000200000

/-!
# Sext 190000 200000 1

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext190000200000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext190000200000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part0 : FanWitness := (.next ([-1320000000000], [7005000000000]) (some (0, 9, 4))
    (some (0, 9, 4)) (.next ([-1515000000000], [6945000000000]) (some (0, 9, 4)) (some (0, 9, 4))
    (.next ([-60000000000], [255000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next
    ([-180000000000], [570000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-375000000000],
    [945000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-180000000000], [375000000000]) (some
    (0, 9, 4)) (some (0, 9, 4)) (.next ([-375000000000], [750000000000]) (some (0, 9, 4)) (some (0,
    9, 4)) (.next ([-4350000000000], [8670000000000]) (some (0, 9, 4)) (some (1, 9, 5)) (.next
    ([-195000000000], [375000000000]) (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-2040000000000],
    [3750000000000]) (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-5100000000000], [9045000000000])
    (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-2295000000000], [3945000000000]) (some (1, 2, 5))
    (some (1, 2, 5)) (.next ([-5295000000000], [9045000000000]) (some (1, 2, 5)) (some (1, 2, 5))
    (.next ([-570000000000], [945000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next
    ([-5490000000000], [8865000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-5670000000000],
    [8670000000000]) (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-5670000000000], [8475000000000])
    (some (1, 2, 5)) (some (1, 2, 5)) (.next ([-390000000000], [570000000000]) (some (1, 2, 5))
    (some (1, 2, 5)) (.next ([-5295000000000], [7725000000000]) (some (1, 2, 5)) (some (1, 2, 5))
    (.next ([-945000000000], [1140000000000]) (some (1, 2, 5)) (some (9, 2, 5)) (.next
    ([-1320000000000], [1515000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6060000000000],
    [6630000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6000000000000], [6375000000000])
    (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6810000000000], [7005000000000]) (some (9, 2, 5))
    (some (9, 2, 5)) (.terminal (some (9, 2, 5)) (some (9, 2, 5)) (some (9, 2,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part1 : FanWitness := (.next ([3945000000000], [5100000000000]) (some (8, 9, 3))
    (some (8, 9, 3)) (.next ([1650000000000], [2295000000000]) (some (8, 9, 3)) (some (8, 9, 3))
    (.next ([3750000000000], [5295000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next
    ([375000000000], [570000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([3375000000000],
    [5490000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([3000000000000], [5670000000000])
    (some (8, 9, 3)) (some (8, 9, 3)) (.next ([2805000000000], [5670000000000]) (some (8, 9, 3))
    (some (8, 9, 3)) (.next ([180000000000], [390000000000]) (some (8, 9, 3)) (some (8, 9, 3))
    (.next ([2430000000000], [5295000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next
    ([195000000000], [945000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([195000000000],
    [1320000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([570000000000], [6060000000000])
    (some (8, 9, 3)) (some (8, 9, 3)) (.next ([375000000000], [6000000000000]) (some (8, 9, 3))
    (some (8, 9, 3)) (.next ([195000000000], [6810000000000]) (some (8, 9, 3)) (some (8, 9, 4))
    (.next ([0], [195000000000]) (some (8, 9, 4)) (some (8, 9, 4)) (.next ([-195000000000],
    [6945000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-375000000000], [7200000000000])
    (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-570000000000], [7140000000000]) (some (0, 9, 4))
    (some (0, 9, 4)) (.next ([-750000000000], [7380000000000]) (some (0, 9, 4)) (some (0, 9, 4))
    (.next ([-945000000000], [7380000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next
    ([-195000000000], [1515000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-945000000000],
    [7320000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-1140000000000], [7320000000000])
    (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-195000000000], [1140000000000]) (some (0, 9, 4))
    (some (0, 9, 4)) fan11Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan12Owner0Part0 : FanWitness := (.next ([-1320000000000], [7005000000000]) (some (0, 9, 4))
    (some (0, 9, 4)) (.next ([-1515000000000], [6945000000000]) (some (0, 9, 4)) (some (0, 9, 4))
    (.next ([-60000000000], [255000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next
    ([-180000000000], [570000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-375000000000],
    [945000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-180000000000], [375000000000]) (some
    (0, 9, 4)) (some (0, 9, 4)) (.next ([-375000000000], [750000000000]) (some (0, 9, 4)) (some (0,
    9, 4)) (.next ([-195000000000], [375000000000]) (some (0, 9, 4)) (some (1, 9, 5)) (.next
    ([-5730000000000], [9570000000000]) (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-570000000000],
    [945000000000]) (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-6480000000000], [9945000000000])
    (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-6675000000000], [9945000000000]) (some (1, 9, 5))
    (some (1, 9, 5)) (.next ([-390000000000], [570000000000]) (some (1, 9, 5)) (some (1, 9, 5))
    (.next ([-6870000000000], [9765000000000]) (some (1, 9, 5)) (some (1, 9, 5)) (.next
    ([-7050000000000], [9570000000000]) (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-7050000000000],
    [9375000000000]) (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-6675000000000], [8625000000000])
    (some (1, 9, 5)) (some (1, 9, 5)) (.next ([-945000000000], [1140000000000]) (some (1, 9, 5))
    (some (9, 9, 5)) (.next ([-1320000000000], [1515000000000]) (some (9, 9, 5)) (some (9, 9, 5))
    (.next ([-2940000000000], [3270000000000]) (some (9, 9, 5)) (some (9, 9, 5)) (.next
    ([-6060000000000], [6630000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-3195000000000],
    [3465000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6000000000000], [6375000000000])
    (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6810000000000], [7005000000000]) (some (9, 2, 5))
    (some (9, 2, 5)) (.terminal (some (9, 2, 5)) (some (9, 2, 5)) (some (9, 2,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan12Owner0Part1 : FanWitness := (.next ([3465000000000], [6480000000000]) (some (8, 9, 3))
    (some (8, 9, 3)) (.next ([3270000000000], [6675000000000]) (some (8, 9, 3)) (some (8, 9, 3))
    (.next ([180000000000], [390000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next
    ([2895000000000], [6870000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([2520000000000],
    [7050000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([2325000000000], [7050000000000])
    (some (8, 9, 3)) (some (8, 9, 3)) (.next ([1950000000000], [6675000000000]) (some (8, 9, 3))
    (some (8, 9, 3)) (.next ([195000000000], [945000000000]) (some (8, 9, 3)) (some (8, 9, 3))
    (.next ([195000000000], [1320000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next
    ([330000000000], [2940000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([570000000000],
    [6060000000000]) (some (8, 9, 3)) (some (8, 9, 3)) (.next ([270000000000], [3195000000000])
    (some (8, 9, 3)) (some (8, 9, 3)) (.next ([375000000000], [6000000000000]) (some (8, 9, 3))
    (some (8, 9, 3)) (.next ([195000000000], [6810000000000]) (some (8, 9, 3)) (some (8, 9, 4))
    (.next ([0], [195000000000]) (some (8, 9, 4)) (some (8, 9, 4)) (.next ([-195000000000],
    [6945000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-375000000000], [7200000000000])
    (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-570000000000], [7140000000000]) (some (0, 9, 4))
    (some (0, 9, 4)) (.next ([-750000000000], [7380000000000]) (some (0, 9, 4)) (some (0, 9, 4))
    (.next ([-945000000000], [7380000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next
    ([-195000000000], [1515000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-945000000000],
    [7320000000000]) (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-1140000000000], [7320000000000])
    (some (0, 9, 4)) (some (0, 9, 4)) (.next ([-195000000000], [1140000000000]) (some (0, 9, 4))
    (some (0, 9, 4)) fan12Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan14Owner0Part0 : FanWitness := (.next ([-195000000000], [1140000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-1320000000000], [7005000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-1140000000000], [5445000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-1515000000000], [6945000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-60000000000],
    [255000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-945000000000], [3930000000000])
    (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-1140000000000], [4125000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-1335000000000], [4500000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-1515000000000], [5070000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-1515000000000], [4875000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-180000000000],
    [570000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-375000000000], [945000000000]) (some
    (9, 2, 4)) (some (9, 2, 4)) (.next ([-4875000000000], [10365000000000]) (some (9, 2, 4)) (some
    (9, 2, 4)) (.next ([-180000000000], [375000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-5070000000000], [10305000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-375000000000],
    [750000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-195000000000], [375000000000]) (some
    (9, 2, 4)) (some (9, 2, 5)) (.next ([-570000000000], [945000000000]) (some (9, 2, 5)) (some (9,
    2, 5)) (.next ([-390000000000], [570000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next
    ([-945000000000], [1140000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-1320000000000],
    [1515000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6060000000000], [6630000000000])
    (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6000000000000], [6375000000000]) (some (9, 2, 5))
    (some (9, 2, 5)) (.next ([-6810000000000], [7005000000000]) (some (9, 2, 5)) (some (9, 2, 5))
    (.terminal (some (9, 2, 5)) (some (9, 2, 5)) (some (9, 2, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan14Owner0Part1 : FanWitness := (.next ([390000000000], [180000000000]) (some (6, 9, 3)) (some
    (9, 9, 3)) (.next ([570000000000], [375000000000]) (some (9, 9, 3)) (some (9, 9, 3)) (.next
    ([5490000000000], [4875000000000]) (some (9, 9, 3)) (some (9, 9, 3)) (.next ([195000000000],
    [180000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next ([5235000000000], [5070000000000])
    (some (9, 2, 3)) (some (9, 2, 3)) (.next ([375000000000], [375000000000]) (some (9, 2, 3)) (some
    (9, 2, 3)) (.next ([180000000000], [195000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next
    ([375000000000], [570000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next ([180000000000],
    [390000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next ([195000000000], [945000000000]) (some
    (9, 2, 3)) (some (9, 2, 3)) (.next ([195000000000], [1320000000000]) (some (9, 2, 3)) (some (9,
    2, 3)) (.next ([570000000000], [6060000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next
    ([375000000000], [6000000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next ([195000000000],
    [6810000000000]) (some (9, 2, 3)) (some (9, 2, 4)) (.next ([0], [195000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-195000000000], [6945000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-375000000000], [7200000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-195000000000], [3555000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-570000000000],
    [7140000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-750000000000], [7380000000000])
    (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-945000000000], [7380000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-195000000000], [1515000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-945000000000], [7320000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-1140000000000], [7320000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    fan14Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan15Owner0Part0 : FanWitness := (.next ([-1320000000000], [7005000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-1515000000000], [6945000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-1005000000000], [4305000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-60000000000], [255000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-1950000000000],
    [6195000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-180000000000], [570000000000])
    (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-1755000000000], [4680000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-375000000000], [945000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-2325000000000], [5820000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-1950000000000], [4875000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-2145000000000],
    [5250000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-2325000000000], [5625000000000])
    (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-180000000000], [375000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-375000000000], [750000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-195000000000], [375000000000]) (some (9, 2, 4)) (some (9, 2, 5)) (.next
    ([-5625000000000], [10305000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-5820000000000],
    [10245000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-570000000000], [945000000000])
    (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-390000000000], [570000000000]) (some (9, 2, 5))
    (some (9, 2, 5)) (.next ([-945000000000], [1140000000000]) (some (9, 2, 5)) (some (9, 2, 5))
    (.next ([-1320000000000], [1515000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next
    ([-6060000000000], [6630000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6000000000000],
    [6375000000000]) (some (9, 2, 5)) (some (9, 2, 5)) (.next ([-6810000000000], [7005000000000])
    (some (9, 2, 5)) (some (9, 2, 5)) (.terminal (some (9, 2, 5)) (some (9, 2, 5)) (some (9, 2,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan15Owner0Part1 : FanWitness := (.next ([3105000000000], [2145000000000]) (some (6, 9, 3))
    (some (6, 9, 3)) (.next ([3300000000000], [2325000000000]) (some (6, 9, 3)) (some (6, 9, 3))
    (.next ([195000000000], [180000000000]) (some (6, 9, 3)) (some (9, 9, 3)) (.next
    ([375000000000], [375000000000]) (some (9, 9, 3)) (some (9, 9, 3)) (.next ([180000000000],
    [195000000000]) (some (9, 9, 3)) (some (9, 9, 3)) (.next ([4680000000000], [5625000000000])
    (some (9, 9, 3)) (some (9, 9, 3)) (.next ([4425000000000], [5820000000000]) (some (9, 2, 3))
    (some (9, 2, 3)) (.next ([375000000000], [570000000000]) (some (9, 2, 3)) (some (9, 2, 3))
    (.next ([180000000000], [390000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next
    ([195000000000], [945000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next ([195000000000],
    [1320000000000]) (some (9, 2, 3)) (some (9, 2, 3)) (.next ([570000000000], [6060000000000])
    (some (9, 2, 3)) (some (9, 2, 3)) (.next ([375000000000], [6000000000000]) (some (9, 2, 3))
    (some (9, 2, 3)) (.next ([195000000000], [6810000000000]) (some (9, 2, 3)) (some (9, 2, 4))
    (.next ([0], [195000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-195000000000],
    [6945000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-375000000000], [7200000000000])
    (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-570000000000], [7140000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) (.next ([-750000000000], [7380000000000]) (some (9, 2, 4)) (some (9, 2, 4))
    (.next ([-945000000000], [7380000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next
    ([-195000000000], [1515000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-945000000000],
    [7320000000000]) (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-1140000000000], [7320000000000])
    (some (9, 2, 4)) (some (9, 2, 4)) (.next ([-195000000000], [1140000000000]) (some (9, 2, 4))
    (some (9, 2, 4)) fan15Owner0Part0))))))))))))))))))))))))

theorem excluded8_1 : ExcludedOn (model8.B 1 ++ [step8.q]) 9000000000000 (model8.caps 1) (model8.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2565000000000], [4350000000000,
      -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([2565000000000], [6060000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([855000000000, -9000000000000], [7770000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [1710000000000, 9000000000000]) none
      none (.next ([-1710000000000, -9000000000000], [3420000000000, 18000000000000]) none none
      (.next ([-4350000000000, 9000000000000], [6915000000000, -9000000000000]) (some (3, 3, 0))
      (some (3, 3, 0)) (.next ([-6060000000000], [8625000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.next ([-7770000000000, -9000000000000], [8625000000000, 0]) (some (3, 1, 0)) (some (3, 1,
      0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_2 : ExcludedOn (model8.B 2 ++ [step8.q]) 9000000000000 (model8.caps 2) (model8.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  apply ExclusionHint.sound (.witnessedFan (.next ([8145000000000, 9000000000000], [1230000000000,
      -9000000000000]) (some (3, 0, 3)) (some (3, 1, 3)) (.next ([6435000000000], [2940000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([4725000000000, -9000000000000], [2940000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([1710000000000, 9000000000000], [1710000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0], [1710000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1230000000000, 9000000000000],
      [9375000000000, 0]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-2940000000000],
      [9375000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2940000000000, 0],
      [7665000000000, -9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-1710000000000,
      -9000000000000], [3420000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 3, 3)) (.terminal
      (some (0, 3, 3)) (some (0, 3, 3)) (some (0, 3, 3))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_6 : ExcludedOn (model8.B 6 ++ [step8.q]) 9000000000000 (model8.caps 6) (model8.ord
    6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2085000000000, 9000000000000], [855000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2565000000000], [4350000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([1710000000000, 9000000000000],
      [7290000000000, -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([375000000000],
      [2565000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [1710000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-855000000000, 9000000000000],
      [2940000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-4350000000000, 9000000000000],
      [6915000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-7290000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-2565000000000], [2940000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_7 : ExcludedOn (model8.B 7 ++ [step8.q]) 9000000000000 (model8.caps 7) (model8.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 9) (den := 9000000000000) (fuel := 12)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([1140000000000, 0], [195000000000,
      9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([375000000000], [1140000000000])
      (some (2, 0, 2)) (some (2, 3, 2)) (.next ([1710000000000, 9000000000000], [7290000000000,
      -9000000000000]) (some (2, 3, 2)) (some (2, 3, 2)) (.next ([375000000000], [8430000000000,
      -9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0, 0], [1710000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-195000000000, -9000000000000],
      [1335000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-1140000000000],
      [1515000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-7290000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-8430000000000, 9000000000000],
      [8805000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2))
      (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_7 : ExcludedOn (model9.B 7 ++ [step9.q]) 9000000000000 (model9.caps 7) (model9.ord
    7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded9_8 : ExcludedOn (model9.B 8 ++ [step9.q]) 9000000000000 (model9.caps 8) (model9.ord
    8) 0 1 100 := by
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
    · exact excluded9_4
    · exact excluded9_5
    · exact excluded9_6
    · exact excluded9_7
    · exact excluded9_8
    · exact (hj rfl).elim
theorem next9 : model9.insert step9 = model10 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded10_0 : ExcludedOn (model10.B 0 ++ [step10.q]) 9000000000000 (model10.caps 0)
    (model10.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 9) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  apply ExclusionHint.sound (.witnessedFan (.next ([1065000000000, 0], [645000000000,
      9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([1710000000000, 9000000000000],
      [7290000000000, -9000000000000]) (some (2, 0, 2)) (some (2, 3, 2)) (.next ([0, 0],
      [1710000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-645000000000,
      -9000000000000], [1710000000000, 9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-7290000000000, 9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (0, 3, 2))
      (.terminal (some (0, 3, 2)) (some (0, 1, 2)) (some (0, 3, 2))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded10_4
    · exact excluded10_5
    · exact excluded10_6
    · exact excluded10_7
    · exact excluded10_8
    · exact (hj rfl).elim
theorem next10 : model10.insert step10 = model11 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded11_0 : ExcludedOn (model11.B 0 ++ [step11.q]) 9000000000000 (model11.caps 0)
    (model11.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6750000000000], [195000000000]) (some (5, 9, 2))
      (some (6, 9, 2)) (.next ([6825000000000], [375000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([6570000000000], [570000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([6630000000000], [750000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6435000000000],
      [945000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([1320000000000], [195000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6375000000000], [945000000000]) (some (6, 9, 2))
      (some (6, 9, 2)) (.next ([6180000000000], [1140000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([945000000000], [195000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([5685000000000], [1320000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([5430000000000],
      [1515000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([195000000000], [60000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([390000000000], [180000000000]) (some (6, 9, 2))
      (some (6, 9, 3)) (.next ([570000000000], [375000000000]) (some (6, 9, 3)) (some (6, 9, 3))
      (.next ([195000000000], [180000000000]) (some (6, 9, 3)) (some (6, 9, 3)) (.next
      ([375000000000], [375000000000]) (some (6, 9, 3)) (some (7, 9, 3)) (.next ([4320000000000],
      [4350000000000]) (some (7, 9, 3)) (some (7, 9, 3)) (.next ([180000000000], [195000000000])
      (some (7, 9, 3)) (some (7, 9, 3)) (.next ([1710000000000], [2040000000000]) (some (7, 9, 3))
      (some (8, 9, 3)) fan11Owner0Part1)))))))))))))))))))) (den :=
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_4 : ExcludedOn (model11.B 4 ++ [step11.q]) 9000000000000 (model11.caps 4)
    (model11.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded11_6 : ExcludedOn (model11.B 6 ++ [step11.q]) 9000000000000 (model11.caps 6)
    (model11.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([7485000000000], [375000000000]) (some (4, 0, 1))
      (some (4, 1, 2)) (.next ([375000000000], [75000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([5625000000000, 0], [2565000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([5625000000000], [4275000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([2040000000000], [1860000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1965000000000],
      [2310000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1710000000000, 9000000000000],
      [6225000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1335000000000,
      9000000000000], [6150000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0,
      0], [1710000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-375000000000],
      [7860000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-75000000000], [450000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-2565000000000, 9000000000000], [8190000000000,
      -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-4275000000000], [9900000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1860000000000], [3900000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([-2310000000000], [4275000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-6225000000000, 9000000000000], [7935000000000, 0]) (some (0, 1, 2)) (some (0, 1, 4))
      (.next ([-6150000000000, 9000000000000], [7485000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4))
      (.terminal (some (0, 1, 4)) (some (0, 1, 4)) (some (0, 1, 4))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded11_4
    · exact (hj rfl).elim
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
  apply ExclusionHint.sound (.witnessedFan (.next ([6750000000000], [195000000000]) (some (5, 9, 2))
      (some (6, 9, 2)) (.next ([6825000000000], [375000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([6570000000000], [570000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([6630000000000], [750000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6435000000000],
      [945000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([1320000000000], [195000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6375000000000], [945000000000]) (some (6, 9, 2))
      (some (6, 9, 2)) (.next ([6180000000000], [1140000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([945000000000], [195000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([5685000000000], [1320000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([5430000000000],
      [1515000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([195000000000], [60000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([390000000000], [180000000000]) (some (6, 9, 2))
      (some (6, 9, 3)) (.next ([570000000000], [375000000000]) (some (6, 9, 3)) (some (6, 9, 3))
      (.next ([195000000000], [180000000000]) (some (6, 9, 3)) (some (6, 9, 3)) (.next
      ([375000000000], [375000000000]) (some (6, 9, 3)) (some (7, 9, 3)) (.next ([180000000000],
      [195000000000]) (some (7, 9, 3)) (some (7, 9, 3)) (.next ([3840000000000], [5730000000000])
      (some (7, 9, 3)) (some (8, 9, 3)) (.next ([375000000000], [570000000000]) (some (8, 9, 3))
      (some (8, 9, 3)) fan12Owner0Part1)))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded12_1 : ExcludedOn (model12.B 1 ++ [step12.q]) 9000000000000 (model12.caps 1)
    (model12.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_2 : ExcludedOn (model12.B 2 ++ [step12.q]) 9000000000000 (model12.caps 2)
    (model12.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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

theorem excluded12_6 : ExcludedOn (model12.B 6 ++ [step12.q]) 9000000000000 (model12.caps 6)
    (model12.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([7485000000000], [375000000000]) (some (4, 0, 1))
      (some (4, 1, 2)) (.next ([6105000000000, 0], [1185000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([375000000000], [75000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([6105000000000], [2895000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([1140000000000], [1380000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1065000000000],
      [1830000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1710000000000, 9000000000000],
      [6225000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1335000000000,
      9000000000000], [6150000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0,
      0], [1710000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-375000000000],
      [7860000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-1185000000000, 9000000000000],
      [7290000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-75000000000],
      [450000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2895000000000], [9000000000000])
      (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1380000000000], [2520000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([-1830000000000], [2895000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([-6225000000000, 9000000000000], [7935000000000, 0]) (some (0, 1, 2)) (some (0, 1, 4))
      (.next ([-6150000000000, 9000000000000], [7485000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4))
      (.terminal (some (0, 1, 4)) (some (0, 1, 4)) (some (0, 1, 4))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact (hj rfl).elim
    · exact excluded12_6
    · exact excluded12_7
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
  refine exclude_checkpoint (.pair 2 9) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_5 : ExcludedOn (model13.B 5 ++ [step13.q]) 9000000000000 (model13.caps 5)
    (model13.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4725000000000], [900000000000]) (some (4, 0, 2))
      (some (4, 1, 2)) (.next ([900000000000], [480000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([3960000000000], [6105000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([3060000000000], [5625000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1710000000000,
      9000000000000], [6105000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([810000000000,
      9000000000000], [5625000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0, 0],
      [1710000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-900000000000],
      [5625000000000]) (some (4, 1, 2)) (some (4, 2, 2)) (.next ([-480000000000], [1380000000000])
      (some (4, 2, 2)) (some (4, 2, 2)) (.next ([-6105000000000], [10065000000000]) (some (4, 2, 2))
      (some (4, 2, 3)) (.next ([-5625000000000], [8685000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-6105000000000, 0], [7815000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 4))
      (.next ([-5625000000000, 0], [6435000000000, 9000000000000]) (some (4, 2, 4)) (some (4, 2, 4))
      (.terminal (some (4, 2, 4)) (some (0, 2, 4)) (some (4, 2, 4))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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

theorem excluded13_8 : ExcludedOn (model13.B 8 ++ [step13.q]) 9000000000000 (model13.caps 8)
    (model13.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_9 : ExcludedOn (model13.B 9 ++ [step13.q]) 9000000000000 (model13.caps 9)
    (model13.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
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

theorem excluded14_0 : ExcludedOn (model14.B 0 ++ [step14.q]) 9000000000000 (model14.caps 0)
    (model14.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6750000000000], [195000000000]) (some (5, 9, 2))
      (some (6, 9, 2)) (.next ([6825000000000], [375000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([3360000000000], [195000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([6570000000000], [570000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6630000000000],
      [750000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6435000000000], [945000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([1320000000000], [195000000000]) (some (6, 9, 2))
      (some (6, 9, 2)) (.next ([6375000000000], [945000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([6180000000000], [1140000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([945000000000], [195000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([5685000000000],
      [1320000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([4305000000000], [1140000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([5430000000000], [1515000000000]) (some (6, 9, 2))
      (some (6, 9, 2)) (.next ([195000000000], [60000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([2985000000000], [945000000000]) (some (6, 9, 2)) (some (6, 9, 3)) (.next
      ([2985000000000], [1140000000000]) (some (6, 9, 3)) (some (6, 9, 3)) (.next ([3165000000000],
      [1335000000000]) (some (6, 9, 3)) (some (6, 9, 3)) (.next ([3555000000000], [1515000000000])
      (some (6, 9, 3)) (some (6, 9, 3)) (.next ([3360000000000], [1515000000000]) (some (6, 9, 3))
      (some (6, 9, 3)) fan14Owner0Part1)))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
  apply ExclusionHint.sound (.witnessedFan (.next ([6210000000000, 9000000000000], [3360000000000,
      -9000000000000]) (some (1, 3, 3)) (some (2, 3, 3)) (.next ([1710000000000, 9000000000000],
      [1710000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([4500000000000],
      [5070000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([2790000000000, -9000000000000],
      [5070000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([0], [1710000000000,
      9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([-3360000000000, 9000000000000],
      [9570000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-1710000000000, -9000000000000],
      [3420000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-5070000000000],
      [9570000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-5070000000000], [7860000000000,
      -9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3, 1)) (some (3, 3,
      1)) (some (3, 3, 1))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded14_5 : ExcludedOn (model14.B 5 ++ [step14.q]) 9000000000000 (model14.caps 5)
    (model14.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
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

theorem excluded15_0 : ExcludedOn (model15.B 0 ++ [step15.q]) 9000000000000 (model15.caps 0)
    (model15.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6750000000000], [195000000000]) (some (5, 9, 2))
      (some (6, 9, 2)) (.next ([6825000000000], [375000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([6570000000000], [570000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([6630000000000], [750000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6435000000000],
      [945000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([1320000000000], [195000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([6375000000000], [945000000000]) (some (6, 9, 2))
      (some (6, 9, 2)) (.next ([6180000000000], [1140000000000]) (some (6, 9, 2)) (some (6, 9, 2))
      (.next ([945000000000], [195000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next
      ([5685000000000], [1320000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([5430000000000],
      [1515000000000]) (some (6, 9, 2)) (some (6, 9, 2)) (.next ([3300000000000], [1005000000000])
      (some (6, 9, 2)) (some (6, 9, 2)) (.next ([195000000000], [60000000000]) (some (6, 9, 2))
      (some (6, 9, 2)) (.next ([4245000000000], [1950000000000]) (some (6, 9, 2)) (some (6, 9, 3))
      (.next ([390000000000], [180000000000]) (some (6, 9, 3)) (some (6, 9, 3)) (.next
      ([2925000000000], [1755000000000]) (some (6, 9, 3)) (some (6, 9, 3)) (.next ([570000000000],
      [375000000000]) (some (6, 9, 3)) (some (6, 9, 3)) (.next ([3495000000000], [2325000000000])
      (some (6, 9, 3)) (some (6, 9, 3)) (.next ([2925000000000], [1950000000000]) (some (6, 9, 3))
      (some (6, 9, 3)) fan15Owner0Part1)))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_5 : ExcludedOn (model15.B 5 ++ [step15.q]) 9000000000000 (model15.caps 5)
    (model15.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded15_6 : ExcludedOn (model15.B 6 ++ [step15.q]) 9000000000000 (model15.caps 6)
    (model15.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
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

end Sext190000200000
end ConwaySoifer.Simplified.Certificates
