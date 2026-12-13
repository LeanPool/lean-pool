/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint250000260000

/-!
# Sint 250000 260000 5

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sint250000260000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sint250000260000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan40Owner0Part0 : FanWitness := (.next ([-750000000000], [1050000000000]) (some (11, 5, 7))
    (some (11, 5, 7)) (.next ([-4875000000000], [6750000000000]) (some (11, 5, 7)) (some (11, 5, 7))
    (.next ([-5505000000000, -2220000000000], [7485000000000, 4440000000000]) (some (11, 5, 7))
    (some (11, 5, 7)) (.next ([-5550000000000], [7425000000000]) (some (11, 5, 7)) (some (11, 5, 7))
    (.next ([-4500000000000], [6000000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-4875000000000], [6375000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next ([-5730000000000,
    -2220000000000], [7410000000000, 4440000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-5625000000000], [7125000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-1500000000000], [1875000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next ([-5805000000000,
    -2220000000000], [7110000000000, 4440000000000]) (some (11, 5, 7)) (some (11, 5, 8)) (.next
    ([-5625000000000], [6750000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next
    ([-6075000000000], [7125000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next ([-5805000000000,
    -2220000000000], [6735000000000, 4440000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next
    ([-6060000000000, -4440000000000], [6930000000000, 2220000000000]) (some (11, 5, 8)) (some (11,
    5, 8)) (.next ([-8250000000000], [9300000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next
    ([-6300000000000], [7050000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next ([-1680000000000,
    -2220000000000], [1860000000000, 4440000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next
    ([-8175000000000], [9000000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next
    ([-7500000000000], [8250000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next
    ([-7875000000000], [8625000000000]) (some (11, 5, 8)) (some (11, 5, 8)) (.next ([-6285000000000,
    -4440000000000], [6855000000000, 2220000000000]) (some (11, 5, 8)) (some (11, 5, 11)) (.next
    ([-6375000000000], [6750000000000]) (some (11, 5, 11)) (some (11, 5, 11)) (.next
    ([-5700000000000], [6000000000000]) (some (11, 5, 11)) (some (11, 5, 11)) (.next
    ([-6360000000000, -4440000000000], [6555000000000, 2220000000000]) (some (11, 5, 11)) (some (11,
    6, 11)) (.terminal (some (11, 6, 11)) (some (11, 6, 11)) (some (11, 6,
    11)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan40Owner0Part1 : FanWitness := (.next ([300000000000], [5700000000000]) (some (11, 3, 6))
    (some (11, 3, 6)) (.next ([195000000000, -2220000000000], [6360000000000, 4440000000000]) (some
    (11, 3, 6)) (some (11, 3, 6)) (.next ([0], [1500000000000]) (some (11, 4, 6)) (some (11, 4, 6))
    (.next ([-180000000000, -2220000000000], [6360000000000, 4440000000000]) (some (11, 4, 6)) (some
    (11, 4, 6)) (.next ([-375000000000], [6000000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next
    ([-765000000000, 4440000000000], [7320000000000, -2220000000000]) (some (11, 4, 6)) (some (11,
    4, 6)) (.next ([-750000000000], [7125000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next
    ([-750000000000], [6000000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next ([-1125000000000],
    [8250000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next ([-1320000000000, 2220000000000],
    [8430000000000, 2220000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next ([-1125000000000],
    [6750000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next ([-1500000000000], [6750000000000])
    (some (11, 4, 6)) (some (11, 4, 6)) (.next ([-2250000000000], [9000000000000]) (some (11, 4, 6))
    (some (11, 4, 6)) (.next ([-375000000000], [1125000000000]) (some (11, 4, 6)) (some (11, 4, 7))
    (.next ([-360000000000, -4440000000000], [930000000000, 2220000000000]) (some (11, 4, 7)) (some
    (11, 4, 7)) (.next ([-375000000000], [750000000000]) (some (11, 4, 7)) (some (11, 5, 7)) (.next
    ([-375000000000], [675000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next ([-570000000000,
    2220000000000], [930000000000, 2220000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-4200000000000], [6750000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-4575000000000], [7125000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-4425000000000], [6675000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-4800000000000], [7050000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-4500000000000], [6375000000000]) (some (11, 5, 7)) (some (11, 5, 7)) (.next
    ([-5325000000000], [7500000000000]) (some (11, 5, 7)) (some (11, 5, 7))
    fan40Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan40Owner0Part2 : FanWitness := (.next ([1875000000000], [4500000000000]) (some (11, 3, 6))
    (some (11, 3, 6)) (.next ([2175000000000], [5325000000000]) (some (11, 3, 6)) (some (11, 3, 6))
    (.next ([300000000000], [750000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next
    ([1875000000000], [4875000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([1980000000000,
    2220000000000], [5505000000000, 2220000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next
    ([1875000000000], [5550000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([1500000000000],
    [4500000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([1500000000000], [4875000000000])
    (some (11, 3, 6)) (some (11, 3, 6)) (.next ([1680000000000, 2220000000000], [5730000000000,
    2220000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([1500000000000], [5625000000000])
    (some (11, 3, 6)) (some (11, 3, 6)) (.next ([375000000000], [1500000000000]) (some (11, 3, 6))
    (some (11, 3, 6)) (.next ([1305000000000, 2220000000000], [5805000000000, 2220000000000]) (some
    (11, 3, 6)) (some (11, 3, 6)) (.next ([1125000000000], [5625000000000]) (some (11, 3, 6)) (some
    (11, 3, 6)) (.next ([1050000000000], [6075000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next
    ([930000000000, 2220000000000], [5805000000000, 2220000000000]) (some (11, 3, 6)) (some (11, 3,
    6)) (.next ([870000000000, -2220000000000], [6060000000000, 4440000000000]) (some (11, 3, 6))
    (some (11, 3, 6)) (.next ([1050000000000], [8250000000000]) (some (11, 3, 6)) (some (11, 3, 6))
    (.next ([750000000000], [6300000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next
    ([180000000000, 2220000000000], [1680000000000, 2220000000000]) (some (11, 3, 6)) (some (11, 3,
    6)) (.next ([825000000000], [8175000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next
    ([750000000000], [7500000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([750000000000],
    [7875000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([570000000000, -2220000000000],
    [6285000000000, 4440000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([375000000000],
    [6375000000000]) (some (11, 3, 6)) (some (11, 3, 6)) fan40Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan40Owner4Part0 : FanWitness := (.next ([1500000000000], [5250000000000]) (some (5, 1, 3))
    (some (5, 1, 6)) (.next ([1050000000000], [5250000000000]) (some (5, 1, 6)) (some (5, 1, 6))
    (.next ([1125000000000], [6000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
    ([150000000000], [1350000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([150000000000],
    [2250000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([0, 0], [2250000000000,
    9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([0, -9000000000000], [3000000000000,
    0]) (some (0, 1, 6)) (some (0, 1, 6)) (.next ([-1125000000000, -9000000000000], [8250000000000,
    9000000000000]) (some (0, 1, 6)) (some (0, 2, 6)) (.next ([-750000000000, -9000000000000],
    [5250000000000, 0]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1200000000000], [6750000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1350000000000], [5400000000000]) (some (0, 2, 6))
    (some (0, 2, 6)) (.next ([-750000000000], [2250000000000]) (some (0, 2, 6)) (some (0, 2, 6))
    (.next ([-2250000000000, -9000000000000], [6300000000000, 9000000000000]) (some (0, 2, 6)) (some
    (0, 3, 6)) (.next ([-2250000000000, -9000000000000], [5400000000000, 0]) (some (0, 3, 6)) (some
    (0, 3, 6)) (.next ([-4125000000000], [8250000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next
    ([-3000000000000], [5250000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next ([-1950000000000],
    [3075000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next ([-4275000000000], [6000000000000])
    (some (0, 3, 6)) (some (0, 3, 6)) (.next ([-5625000000000], [7500000000000]) (some (0, 3, 6))
    (some (0, 3, 6)) (.next ([-5250000000000], [6750000000000]) (some (0, 3, 6)) (some (0, 3, 6))
    (.next ([-5250000000000], [6300000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next
    ([-6000000000000], [7125000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next ([-1350000000000],
    [1500000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next ([-2250000000000], [2400000000000])
    (some (0, 3, 6)) (some (0, 3, 6)) (.terminal (some (0, 3, 6)) (some (0, 3, 6)) (some (0, 3,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan41Owner4Part0 : FanWitness := (.next ([2250000000000], [3000000000000]) (some (5, 6, 3))
    (some (5, 6, 3)) (.next ([1125000000000], [1875000000000]) (some (5, 6, 3)) (some (5, 6, 3))
    (.next ([1275000000000], [4125000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next
    ([1500000000000], [5250000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([1050000000000],
    [5250000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([150000000000], [1350000000000])
    (some (5, 6, 3)) (some (5, 6, 3)) (.next ([150000000000], [2250000000000]) (some (5, 6, 3))
    (some (5, 6, 4)) (.next ([0, 0], [2250000000000, 9000000000000]) (some (5, 6, 4)) (some (5, 6,
    4)) (.next ([0, -9000000000000], [3000000000000, 0]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-750000000000, -9000000000000], [5250000000000, 0]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-1200000000000], [6750000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-1350000000000],
    [5400000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-750000000000], [2250000000000])
    (some (0, 6, 4)) (some (0, 6, 5)) (.next ([-2250000000000, -9000000000000], [6300000000000,
    9000000000000]) (some (0, 6, 5)) (some (0, 6, 5)) (.next ([-2250000000000, -9000000000000],
    [5400000000000, 0]) (some (0, 6, 5)) (some (0, 6, 5)) (.next ([-2625000000000], [5250000000000])
    (some (0, 6, 5)) (some (0, 6, 5)) (.next ([-4125000000000], [8175000000000]) (some (0, 3, 5))
    (some (0, 3, 5)) (.next ([-3000000000000], [5250000000000]) (some (0, 3, 5)) (some (0, 3, 5))
    (.next ([-1875000000000], [3000000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next
    ([-4125000000000], [5400000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-5250000000000],
    [6750000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-5250000000000], [6300000000000])
    (some (0, 3, 5)) (some (0, 3, 5)) (.next ([-1350000000000], [1500000000000]) (some (0, 3, 5))
    (some (0, 3, 5)) (.next ([-2250000000000], [2400000000000]) (some (0, 3, 5)) (some (0, 3, 5))
    (.terminal (some (0, 3, 5)) (some (0, 3, 5)) (some (0, 3, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan42Owner4Part0 : FanWitness := (.next ([1950000000000], [2250000000000]) (some (5, 1, 6))
    (some (5, 1, 6)) (.next ([2250000000000], [3000000000000]) (some (5, 1, 6)) (some (5, 1, 6))
    (.next ([450000000000], [1500000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next
    ([1500000000000], [5250000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1050000000000],
    [5250000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([150000000000], [1350000000000])
    (some (5, 1, 6)) (some (5, 1, 6)) (.next ([150000000000], [2250000000000]) (some (5, 1, 6))
    (some (5, 1, 6)) (.next ([0, 0], [2250000000000, 9000000000000]) (some (5, 1, 6)) (some (5, 1,
    6)) (.next ([0, -9000000000000], [3000000000000, 0]) (some (0, 1, 6)) (some (0, 1, 6)) (.next
    ([-750000000000, -9000000000000], [5250000000000, 0]) (some (0, 1, 6)) (some (0, 2, 6)) (.next
    ([-1200000000000], [6750000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1350000000000],
    [5400000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-2250000000000, -9000000000000],
    [7200000000000, 0]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-750000000000], [2250000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-2250000000000, -9000000000000], [6300000000000,
    9000000000000]) (some (0, 2, 6)) (some (0, 3, 6)) (.next ([-2250000000000, -9000000000000],
    [5400000000000, 0]) (some (0, 3, 6)) (some (0, 3, 6)) (.next ([-3150000000000], [7200000000000])
    (some (0, 3, 6)) (some (0, 3, 6)) (.next ([-2250000000000], [4200000000000]) (some (0, 3, 5))
    (some (0, 3, 5)) (.next ([-3000000000000], [5250000000000]) (some (0, 3, 5)) (some (0, 3, 5))
    (.next ([-1500000000000], [1950000000000]) (some (0, 3, 5)) (some (0, 3, 5)) (.next
    ([-5250000000000], [6750000000000]) (some (0, 3, 5)) (some (0, 6, 5)) (.next ([-5250000000000],
    [6300000000000]) (some (0, 6, 5)) (some (0, 6, 5)) (.next ([-1350000000000], [1500000000000])
    (some (0, 6, 5)) (some (0, 6, 5)) (.next ([-2250000000000], [2400000000000]) (some (0, 6, 5))
    (some (0, 6, 5)) (.terminal (some (0, 6, 5)) (some (0, 6, 5)) (some (0, 6,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan43Owner6Part0 : FanWitness := (.next ([1875000000000, 9000000000000], [2625000000000,
    -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2625000000000], [4500000000000])
    (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2250000000000, -9000000000000], [4162500000000,
    9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([712500000000], [1875000000000]) (some
    (0, 1, 4)) (some (0, 1, 4)) (.next ([750000000000, 0], [2250000000000, -9000000000000]) (some
    (0, 1, 4)) (some (6, 1, 4)) (.next ([750000000000], [4500000000000]) (some (6, 1, 4)) (some (6,
    2, 4)) (.next ([375000000000], [3750000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next
    ([375000000000, -9000000000000], [6750000000000, 9000000000000]) (some (6, 2, 4)) (some (6, 2,
    4)) (.next ([0], [1537500000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([-375000000000],
    [4875000000000]) (some (6, 2, 4)) (some (6, 3, 4)) (.next ([-1500000000000, -9000000000000],
    [6750000000000, 9000000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-1912500000000],
    [6412500000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-1162500000000], [3750000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-1875000000000], [4125000000000]) (some (6, 3, 4))
    (some (6, 3, 4)) (.next ([-2250000000000, -9000000000000], [4500000000000, 18000000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2625000000000, -9000000000000], [4875000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2625000000000, 9000000000000], [4500000000000])
    (some (6, 3, 4)) (some (6, 3, 5)) (.next ([-4500000000000], [7125000000000]) (some (6, 3, 5))
    (some (6, 3, 5)) (.next ([-4162500000000, -9000000000000], [6412500000000]) (some (6, 3, 5))
    (some (6, 3, 5)) (.next ([-1875000000000], [2587500000000]) (some (6, 3, 5)) (some (6, 3, 5))
    (.next ([-2250000000000, 9000000000000], [3000000000000, -9000000000000]) (some (6, 3, 5)) (some
    (6, 3, 5)) (.next ([-4500000000000], [5250000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next
    ([-3750000000000], [4125000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-6750000000000,
    -9000000000000], [7125000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.terminal (some (6, 3, 5))
    (some (1, 3, 0)) (some (6, 3, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan46Owner0Part0 : FanWitness := (.next ([-3180000000000, -2220000000000], [6570000000000,
    -2220000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-4425000000000], [8925000000000])
    (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-3375000000000], [6750000000000]) (some (0, 8, 5))
    (some (0, 8, 5)) (.next ([-1245000000000, 2220000000000], [2355000000000, 2220000000000]) (some
    (0, 8, 5)) (some (0, 8, 5)) (.next ([-375000000000], [675000000000]) (some (0, 8, 5)) (some (0,
    8, 5)) (.next ([-5700000000000], [9450000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next
    ([-4950000000000], [8175000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-6000000000000],
    [9675000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-5175000000000], [8100000000000])
    (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-6375000000000], [9750000000000]) (some (0, 8, 5))
    (some (0, 8, 5)) (.next ([-5250000000000], [7800000000000]) (some (0, 8, 5)) (some (0, 8, 5))
    (.next ([-6750000000000], [9750000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next
    ([-5250000000000], [7425000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-750000000000],
    [1050000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-2175000000000], [2925000000000])
    (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-300000000000], [375000000000]) (some (0, 8, 5))
    (some (0, 8, 5)) (.next ([-6075000000000], [7125000000000]) (some (0, 8, 5)) (some (0, 8, 6))
    (.next ([-6060000000000, -4440000000000], [6930000000000, 2220000000000]) (some (0, 8, 6)) (some
    (0, 8, 6)) (.next ([-6300000000000], [7050000000000]) (some (0, 8, 6)) (some (0, 8, 6)) (.next
    ([-675000000000], [750000000000]) (some (0, 8, 6)) (some (0, 8, 6)) (.next ([-6285000000000,
    -4440000000000], [6855000000000, 2220000000000]) (some (0, 8, 6)) (some (0, 8, 6)) (.next
    ([-6375000000000], [6750000000000]) (some (0, 8, 6)) (some (0, 8, 6)) (.next ([-5700000000000],
    [6000000000000]) (some (0, 8, 6)) (some (0, 8, 6)) (.next ([-6360000000000, -4440000000000],
    [6555000000000, 2220000000000]) (some (0, 8, 6)) (some (0, 8, 6)) (.terminal (some (0, 8, 6))
    (some (0, 8, 6)) (some (0, 8, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan46Owner0Part1 : FanWitness := (.next ([3375000000000], [6375000000000]) (some (7, 8, 4))
    (some (7, 8, 4)) (.next ([2550000000000], [5250000000000]) (some (7, 8, 4)) (some (7, 8, 4))
    (.next ([3000000000000], [6750000000000]) (some (7, 8, 4)) (some (7, 8, 4)) (.next
    ([2175000000000], [5250000000000]) (some (7, 8, 4)) (some (7, 8, 4)) (.next ([300000000000],
    [750000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next ([750000000000], [2175000000000]) (some
    (0, 8, 4)) (some (0, 8, 4)) (.next ([75000000000], [300000000000]) (some (0, 8, 4)) (some (0, 8,
    4)) (.next ([1050000000000], [6075000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next
    ([870000000000, -2220000000000], [6060000000000, 4440000000000]) (some (0, 8, 4)) (some (0, 8,
    4)) (.next ([750000000000], [6300000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next
    ([75000000000], [675000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next ([570000000000,
    -2220000000000], [6285000000000, 4440000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next
    ([375000000000], [6375000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next ([300000000000],
    [5700000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next ([195000000000, -2220000000000],
    [6360000000000, 4440000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next ([0], [6375000000000])
    (some (0, 8, 4)) (some (0, 8, 4)) (.next ([-180000000000, -2220000000000], [6360000000000,
    4440000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next ([-375000000000], [6000000000000])
    (some (0, 8, 4)) (some (0, 8, 4)) (.next ([-750000000000], [6000000000000]) (some (0, 8, 4))
    (some (0, 8, 4)) (.next ([-75000000000], [300000000000]) (some (0, 8, 4)) (some (0, 8, 4))
    (.next ([-375000000000], [1125000000000]) (some (0, 8, 4)) (some (0, 8, 5)) (.next
    ([-2250000000000], [6000000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([-360000000000,
    -4440000000000], [930000000000, 2220000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next
    ([-1050000000000], [2175000000000]) (some (0, 8, 5)) (some (0, 8, 5))
    fan46Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan46Owner6Part0 : FanWitness := (.next ([375000000000, 9000000000000], [4500000000000]) (some
    (0, 2, 7)) (some (0, 3, 7)) (.next ([375000000000], [5250000000000]) (some (0, 3, 7)) (some (0,
    3, 7)) (.next ([0], [1537500000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-375000000000],
    [4875000000000]) (some (0, 3, 7)) (some (0, 4, 7)) (.next ([-750000000000, -9000000000000],
    [6750000000000, 9000000000000]) (some (0, 4, 7)) (some (0, 4, 7)) (.next ([-412500000000],
    [3000000000000]) (some (0, 4, 7)) (some (0, 4, 7)) (.next ([-787500000000], [4125000000000])
    (some (0, 4, 7)) (some (1, 4, 7)) (.next ([-1875000000000, -9000000000000], [7500000000000,
    9000000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-1912500000000], [6412500000000])
    (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-375000000000], [1125000000000]) (some (1, 4, 7))
    (some (1, 4, 7)) (.next ([-1875000000000], [4500000000000]) (some (1, 4, 7)) (some (2, 4, 7))
    (.next ([-3000000000000], [7125000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next
    ([-2250000000000, -9000000000000], [4500000000000, 18000000000000]) (some (2, 4, 7)) (some (2,
    4, 7)) (.next ([-4125000000000], [7875000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next
    ([-2625000000000, -9000000000000], [4875000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next
    ([-2625000000000, 9000000000000], [4500000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next
    ([-2250000000000, 9000000000000], [3750000000000, -9000000000000]) (some (2, 4, 7)) (some (2, 4,
    7)) (.next ([-4162500000000, -9000000000000], [6412500000000]) (some (2, 4, 7)) (some (2, 4, 7))
    (.next ([-3000000000000], [4125000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next
    ([-4500000000000], [6000000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-4125000000000],
    [4875000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-3000000000000, 9000000000000],
    [3375000000000, -9000000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-4500000000000, 0],
    [4875000000000, 9000000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-5250000000000],
    [5625000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.terminal (some (2, 4, 7)) (some (2, 4, 0))
    (some (2, 4, 7)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan47Owner6Part0 : FanWitness := (.next ([0], [1537500000000]) (some (0, 3, 7)) (some (0, 3, 7))
    (.next ([-375000000000], [4875000000000]) (some (0, 3, 7)) (some (0, 4, 7)) (.next
    ([-750000000000, -9000000000000], [6750000000000, 9000000000000]) (some (0, 4, 7)) (some (0, 4,
    7)) (.next ([-412500000000], [3000000000000]) (some (0, 4, 7)) (some (0, 4, 7)) (.next
    ([-787500000000], [4125000000000]) (some (0, 4, 7)) (some (1, 4, 7)) (.next ([-1875000000000,
    -9000000000000], [7500000000000, 9000000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next
    ([-2325000000000], [8325000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-1912500000000],
    [6412500000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-375000000000], [1125000000000])
    (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-3450000000000], [9075000000000]) (some (1, 4, 7))
    (some (2, 4, 7)) (.next ([-2250000000000, -9000000000000], [4500000000000, 18000000000000])
    (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-2625000000000, -9000000000000], [4875000000000])
    (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-2625000000000, 9000000000000], [4500000000000])
    (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-2250000000000, 9000000000000], [3750000000000,
    -9000000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-3825000000000, 0], [6075000000000,
    9000000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-4162500000000, -9000000000000],
    [6412500000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-3000000000000], [4125000000000])
    (some (2, 4, 7)) (some (2, 4, 7)) (.next ([-4500000000000], [6000000000000]) (some (2, 4, 7))
    (some (2, 4, 7)) (.next ([-4125000000000], [4875000000000]) (some (2, 4, 7)) (some (2, 4, 7))
    (.next ([-4200000000000], [4875000000000]) (some (2, 4, 7)) (some (2, 4, 7)) (.next
    ([-3000000000000, 9000000000000], [3375000000000, -9000000000000]) (some (2, 4, 6)) (some (2, 4,
    6)) (.next ([-5737500000000], [6412500000000]) (some (2, 4, 6)) (some (2, 4, 6)) (.next
    ([-4162500000000, 9000000000000], [4500000000000]) (some (2, 4, 6)) (some (2, 4, 6)) (.next
    ([-5250000000000], [5625000000000]) (some (2, 4, 6)) (some (2, 4, 6)) (.terminal (some (2, 4,
    6)) (some (2, 4, 0)) (some (2, 4, 6)))))))))))))))))))))))))))

theorem excluded40_0 : ExcludedOn (model40.B 0 ++ [step40.q]) 9000000000000 (model40.caps 0)
    (model40.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6180000000000, 2220000000000], [180000000000,
      2220000000000]) (some (11, 11, 6)) (some (11, 11, 6)) (.next ([5625000000000], [375000000000])
      (some (11, 11, 6)) (some (11, 11, 6)) (.next ([6555000000000, 2220000000000], [765000000000,
      -4440000000000]) (some (11, 11, 6)) (some (11, 11, 6)) (.next ([6375000000000],
      [750000000000]) (some (11, 2, 6)) (some (11, 2, 6)) (.next ([5250000000000], [750000000000])
      (some (11, 2, 6)) (some (11, 2, 6)) (.next ([7125000000000], [1125000000000]) (some (11, 2,
      6)) (some (11, 2, 6)) (.next ([7110000000000, 4440000000000], [1320000000000, -2220000000000])
      (some (11, 2, 6)) (some (11, 2, 6)) (.next ([5625000000000], [1125000000000]) (some (11, 2,
      6)) (some (11, 2, 6)) (.next ([5250000000000], [1500000000000]) (some (11, 2, 6)) (some (11,
      2, 6)) (.next ([6750000000000], [2250000000000]) (some (11, 2, 6)) (some (11, 2, 6)) (.next
      ([750000000000], [375000000000]) (some (11, 2, 6)) (some (11, 2, 6)) (.next ([570000000000,
      -2220000000000], [360000000000, 4440000000000]) (some (11, 2, 6)) (some (11, 2, 6)) (.next
      ([375000000000], [375000000000]) (some (11, 2, 6)) (some (11, 3, 6)) (.next ([300000000000],
      [375000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([360000000000, 4440000000000],
      [570000000000, -2220000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([2550000000000],
      [4200000000000]) (some (11, 3, 6)) (some (11, 3, 6)) (.next ([2550000000000], [4575000000000])
      (some (11, 3, 6)) (some (11, 3, 6)) (.next ([2250000000000], [4425000000000]) (some (11, 3,
      6)) (some (11, 3, 6)) (.next ([2250000000000], [4800000000000]) (some (11, 3, 6)) (some (11,
      3, 6)) fan40Owner0Part2))))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded40_1 : ExcludedOn (model40.B 1 ++ [step40.q]) 9000000000000 (model40.caps 1)
    (model40.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_2 : ExcludedOn (model40.B 2 ++ [step40.q]) 9000000000000 (model40.caps 2)
    (model40.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_4 : ExcludedOn (model40.B 4 ++ [step40.q]) 9000000000000 (model40.caps 4)
    (model40.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3000000000000, -9000000000000], [0,
      9000000000000]) (some (6, 0, 3)) (some (6, 1, 3)) (.next ([7125000000000, 0], [1125000000000,
      9000000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([4500000000000, -9000000000000],
      [750000000000, 9000000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([5550000000000],
      [1200000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([4050000000000], [1350000000000])
      (some (6, 1, 3)) (some (6, 1, 3)) (.next ([1500000000000], [750000000000]) (some (6, 1, 3))
      (some (6, 1, 3)) (.next ([4050000000000, 0], [2250000000000, 9000000000000]) (some (6, 1, 3))
      (some (6, 1, 3)) (.next ([3150000000000, -9000000000000], [2250000000000, 9000000000000])
      (some (6, 1, 3)) (some (6, 1, 3)) (.next ([4125000000000], [4125000000000]) (some (6, 1, 3))
      (some (6, 1, 3)) (.next ([2250000000000], [3000000000000]) (some (6, 1, 3)) (some (6, 1, 3))
      (.next ([1125000000000], [1950000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next
      ([1725000000000], [4275000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([1875000000000],
      [5625000000000]) (some (5, 1, 3)) (some (5, 1, 3)) fan40Owner4Part0)))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded40_5 : ExcludedOn (model40.B 5 ++ [step40.q]) 9000000000000 (model40.caps 5)
    (model40.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_6 : ExcludedOn (model40.B 6 ++ [step40.q]) 9000000000000 (model40.caps 6)
    (model40.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_7 : ExcludedOn (model40.B 7 ++ [step40.q]) 9000000000000 (model40.caps 7)
    (model40.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_8 : ExcludedOn (model40.B 8 ++ [step40.q]) 9000000000000 (model40.caps 8)
    (model40.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded40_9 : ExcludedOn (model40.B 9 ++ [step40.q]) 9000000000000 (model40.caps 9)
    (model40.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 6 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_1 : ExcludedOn (model41.B 1 ++ [step41.q]) 9000000000000 (model41.caps 1)
    (model41.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_2 : ExcludedOn (model41.B 2 ++ [step41.q]) 9000000000000 (model41.caps 2)
    (model41.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_3 : ExcludedOn (model41.B 3 ++ [step41.q]) 9000000000000 (model41.caps 3)
    (model41.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_4 : ExcludedOn (model41.B 4 ++ [step41.q]) 9000000000000 (model41.caps 4)
    (model41.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3000000000000, -9000000000000], [0,
      9000000000000]) (some (5, 0, 3)) (some (5, 6, 3)) (.next ([4500000000000, -9000000000000],
      [750000000000, 9000000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([5550000000000],
      [1200000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([4050000000000], [1350000000000])
      (some (5, 6, 3)) (some (5, 6, 3)) (.next ([1500000000000], [750000000000]) (some (5, 6, 3))
      (some (5, 6, 3)) (.next ([4050000000000, 0], [2250000000000, 9000000000000]) (some (5, 6, 3))
      (some (5, 6, 3)) (.next ([3150000000000, -9000000000000], [2250000000000, 9000000000000])
      (some (5, 6, 3)) (some (5, 6, 3)) (.next ([2625000000000], [2625000000000]) (some (5, 6, 3))
      (some (5, 6, 3)) (.next ([4050000000000], [4125000000000]) (some (5, 6, 3)) (some (5, 6, 3))
      fan41Owner4Part0)))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded41_6 : ExcludedOn (model41.B 6 ++ [step41.q]) 9000000000000 (model41.caps 6)
    (model41.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_7 : ExcludedOn (model41.B 7 ++ [step41.q]) 9000000000000 (model41.caps 7)
    (model41.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_8 : ExcludedOn (model41.B 8 ++ [step41.q]) 9000000000000 (model41.caps 8)
    (model41.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded41_9 : ExcludedOn (model41.B 9 ++ [step41.q]) 9000000000000 (model41.caps 9)
    (model41.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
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

theorem excluded42_1 : ExcludedOn (model42.B 1 ++ [step42.q]) 9000000000000 (model42.caps 1)
    (model42.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_2 : ExcludedOn (model42.B 2 ++ [step42.q]) 9000000000000 (model42.caps 2)
    (model42.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_3 : ExcludedOn (model42.B 3 ++ [step42.q]) 9000000000000 (model42.caps 3)
    (model42.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6000000000000], [75000000000]) (some (3, 0, 5))
      (some (4, 0, 5)) (.next ([6750000000000, -9000000000000], [450000000000, 9000000000000]) (some
      (4, 0, 5)) (some (4, 0, 5)) (.next ([7125000000000], [1875000000000]) (some (4, 0, 5)) (some
      (4, 5, 5)) (.next ([6750000000000], [1875000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next
      ([5325000000000], [1875000000000, 9000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next
      ([5325000000000], [2250000000000, 9000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next
      ([750000000000, -9000000000000], [375000000000, 9000000000000]) (some (4, 5, 3)) (some (4, 5,
      3)) (.next ([4200000000000], [3000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next
      ([1800000000000], [7200000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([375000000000],
      [4950000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([0], [2250000000000,
      9000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([-75000000000], [6075000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-450000000000, -9000000000000], [7200000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1875000000000], [9000000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-1875000000000], [8625000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-1875000000000, -9000000000000], [7200000000000, 9000000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-2250000000000, -9000000000000], [7575000000000, 9000000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-375000000000, -9000000000000], [1125000000000])
      (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-3000000000000], [7200000000000]) (some (0, 5, 3))
      (some (0, 5, 3)) (.next ([-7200000000000], [9000000000000]) (some (0, 5, 3)) (some (0, 5, 3))
      (.next ([-4950000000000], [5325000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal (some
      (0, 5, 3)) (some (0, 5, 3)) (some (0, 5, 3))))))))))))))))))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded42_4 : ExcludedOn (model42.B 4 ++ [step42.q]) 9000000000000 (model42.caps 4)
    (model42.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3000000000000, -9000000000000], [0,
      9000000000000]) (some (5, 0, 6)) (some (5, 1, 6)) (.next ([4500000000000, -9000000000000],
      [750000000000, 9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([5550000000000],
      [1200000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([4050000000000], [1350000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([4950000000000, -9000000000000], [2250000000000,
      9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1500000000000], [750000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([4050000000000, 0], [2250000000000, 9000000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) (.next ([3150000000000, -9000000000000], [2250000000000,
      9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([4050000000000], [3150000000000])
      (some (5, 1, 6)) (some (5, 1, 6)) fan42Owner4Part0)))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded42_5 : ExcludedOn (model42.B 5 ++ [step42.q]) 9000000000000 (model42.caps 5)
    (model42.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7200000000000], [1800000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([4875000000000], [1575000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([4875000000000, 0], [2250000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([4200000000000, -9000000000000], [2250000000000, 9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([4950000000000, -9000000000000], [4050000000000, 9000000000000])
      (some (4, 1, 2)) (some (4, 1, 3)) (.next ([3075000000000], [4125000000000]) (some (4, 1, 3))
      (some (4, 1, 3)) (.next ([750000000000], [1800000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([0], [4875000000000]) (some (0, 1, 3)) (some (0, 1, 4)) (.next ([-1800000000000],
      [9000000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-1575000000000], [6450000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2250000000000, -9000000000000], [7125000000000,
      9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2250000000000, -9000000000000],
      [6450000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-4050000000000, -9000000000000],
      [9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-4125000000000], [7200000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1800000000000], [2550000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2,
      4))))))))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded42_6 : ExcludedOn (model42.B 6 ++ [step42.q]) 9000000000000 (model42.caps 6)
    (model42.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_7 : ExcludedOn (model42.B 7 ++ [step42.q]) 9000000000000 (model42.caps 7)
    (model42.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_8 : ExcludedOn (model42.B 8 ++ [step42.q]) 9000000000000 (model42.caps 8)
    (model42.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded42_9 : ExcludedOn (model42.B 9 ++ [step42.q]) 9000000000000 (model42.caps 9)
    (model42.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked42 : StepValid model42 9000000000000 step42 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded42_1
    · exact excluded42_2
    · exact excluded42_3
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
  refine exclude_checkpoint (.pair 4 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_1 : ExcludedOn (model43.B 1 ++ [step43.q]) 9000000000000 (model43.caps 1)
    (model43.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_2 : ExcludedOn (model43.B 2 ++ [step43.q]) 9000000000000 (model43.caps 2)
    (model43.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_3 : ExcludedOn (model43.B 3 ++ [step43.q]) 9000000000000 (model43.caps 3)
    (model43.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_4 : ExcludedOn (model43.B 4 ++ [step43.q]) 9000000000000 (model43.caps 4)
    (model43.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_6 : ExcludedOn (model43.B 6 ++ [step43.q]) 9000000000000 (model43.caps 6)
    (model43.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000], [375000000000]) (some (0, 1, 3))
      (some (0, 1, 4)) (.next ([5250000000000], [1500000000000, 9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([4500000000000], [1912500000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([2587500000000], [1162500000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([2250000000000], [1875000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2250000000000,
      9000000000000], [2250000000000, 9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([2250000000000, -9000000000000], [2625000000000, 9000000000000]) (some (0, 1, 4)) (some (0,
      1, 4)) fan43Owner6Part0))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded43_7 : ExcludedOn (model43.B 7 ++ [step43.q]) 9000000000000 (model43.caps 7)
    (model43.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_8 : ExcludedOn (model43.B 8 ++ [step43.q]) 9000000000000 (model43.caps 8)
    (model43.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded43_9 : ExcludedOn (model43.B 9 ++ [step43.q]) 9000000000000 (model43.caps 9)
    (model43.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded43_3
    · exact excluded43_4
    · exact (hj rfl).elim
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
  refine exclude_checkpoint (.pair 4 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_1 : ExcludedOn (model44.B 1 ++ [step44.q]) 9000000000000 (model44.caps 1)
    (model44.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_2 : ExcludedOn (model44.B 2 ++ [step44.q]) 9000000000000 (model44.caps 2)
    (model44.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_3 : ExcludedOn (model44.B 3 ++ [step44.q]) 9000000000000 (model44.caps 3)
    (model44.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_4 : ExcludedOn (model44.B 4 ++ [step44.q]) 9000000000000 (model44.caps 4)
    (model44.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_5 : ExcludedOn (model44.B 5 ++ [step44.q]) 9000000000000 (model44.caps 5)
    (model44.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2250000000000, -9000000000000], [375000000000,
      9000000000000]) (some (4, 0, 5)) (some (4, 1, 5)) (.next ([4875000000000], [1575000000000])
      (some (4, 1, 5)) (some (4, 1, 5)) (.next ([4875000000000, 0], [2250000000000, 9000000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([3000000000000], [1500000000000]) (some (0, 1, 5))
      (some (0, 1, 5)) (.next ([4200000000000, -9000000000000], [2250000000000, 9000000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([1950000000000], [1875000000000]) (some (0, 1, 5))
      (some (0, 1, 5)) (.next ([3375000000000], [4500000000000]) (some (0, 1, 5)) (some (0, 1, 5))
      (.next ([1875000000000], [2625000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
      ([1950000000000], [3000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([2250000000000],
      [4500000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([750000000000, -9000000000000],
      [1500000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([0], [4875000000000]) (some (0, 1,
      4)) (some (0, 1, 4)) (.next ([-375000000000, -9000000000000], [2625000000000]) (some (0, 1,
      4)) (some (0, 2, 4)) (.next ([-1575000000000], [6450000000000]) (some (0, 2, 4)) (some (0, 2,
      4)) (.next ([-2250000000000, -9000000000000], [7125000000000, 9000000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-1500000000000], [4500000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-2250000000000, -9000000000000], [6450000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-1875000000000], [3825000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-4500000000000], [7875000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-2625000000000], [4500000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-3000000000000], [4950000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-4500000000000], [6750000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1500000000000,
      0], [2250000000000, -9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some (0, 2,
      4)) (some (0, 5, 4)) (some (0, 5, 4))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded44_7 : ExcludedOn (model44.B 7 ++ [step44.q]) 9000000000000 (model44.caps 7)
    (model44.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_8 : ExcludedOn (model44.B 8 ++ [step44.q]) 9000000000000 (model44.caps 8)
    (model44.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded44_9 : ExcludedOn (model44.B 9 ++ [step44.q]) 9000000000000 (model44.caps 9)
    (model44.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded44_2
    · exact excluded44_3
    · exact excluded44_4
    · exact excluded44_5
    · exact (hj rfl).elim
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
  refine exclude_checkpoint (.pair 4 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_1 : ExcludedOn (model45.B 1 ++ [step45.q]) 9000000000000 (model45.caps 1)
    (model45.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_2 : ExcludedOn (model45.B 2 ++ [step45.q]) 9000000000000 (model45.caps 2)
    (model45.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_3 : ExcludedOn (model45.B 3 ++ [step45.q]) 9000000000000 (model45.caps 3)
    (model45.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_4 : ExcludedOn (model45.B 4 ++ [step45.q]) 9000000000000 (model45.caps 4)
    (model45.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_5 : ExcludedOn (model45.B 5 ++ [step45.q]) 9000000000000 (model45.caps 5)
    (model45.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3375000000000], [375000000000]) (some (4, 0, 5))
      (some (4, 1, 5)) (.next ([2250000000000, -9000000000000], [375000000000, 9000000000000]) (some
      (4, 1, 5)) (some (4, 1, 5)) (.next ([4875000000000], [1575000000000]) (some (4, 1, 5)) (some
      (4, 1, 5)) (.next ([1125000000000, -9000000000000], [375000000000]) (some (0, 1, 5)) (some (0,
      1, 5)) (.next ([4875000000000, 0], [2250000000000, 9000000000000]) (some (0, 1, 5)) (some (0,
      1, 5)) (.next ([4200000000000, -9000000000000], [2250000000000, 9000000000000]) (some (0, 1,
      5)) (some (0, 1, 5)) (.next ([4500000000000], [3750000000000]) (some (0, 1, 5)) (some (0, 1,
      5)) (.next ([1950000000000], [1875000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
      ([2700000000000], [3375000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([1875000000000],
      [2625000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2250000000000], [4500000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([0], [4875000000000]) (some (0, 1, 4)) (some (0, 1,
      4)) (.next ([-375000000000], [3750000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next
      ([-375000000000, -9000000000000], [2625000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-1575000000000], [6450000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-375000000000,
      0], [1500000000000, -9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([-2250000000000, -9000000000000], [7125000000000, 9000000000000]) (some (0, 2, 4)) (some (0,
      5, 4)) (.next ([-2250000000000, -9000000000000], [6450000000000]) (some (0, 5, 4)) (some (0,
      5, 4)) (.next ([-3750000000000], [8250000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([-1875000000000], [3825000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([-3375000000000], [6075000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([-2625000000000], [4500000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.next
      ([-4500000000000], [6750000000000]) (some (0, 5, 4)) (some (0, 5, 4)) (.terminal (some (0, 5,
      4)) (some (0, 5, 4)) (some (0, 5, 4))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded45_7 : ExcludedOn (model45.B 7 ++ [step45.q]) 9000000000000 (model45.caps 7)
    (model45.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_8 : ExcludedOn (model45.B 8 ++ [step45.q]) 9000000000000 (model45.caps 8)
    (model45.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded45_9 : ExcludedOn (model45.B 9 ++ [step45.q]) 9000000000000 (model45.caps 9)
    (model45.ord 9) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3750000000000], [675000000000]) (some (3, 0, 1))
      (some (3, 1, 2)) (.next ([3750000000000], [5625000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([1800000000000], [3150000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([600000000000], [5625000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0],
      [4950000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-675000000000], [4425000000000])
      (some (3, 1, 3)) (some (3, 1, 3)) (.next ([-5625000000000], [9375000000000]) (some (0, 1, 3))
      (some (0, 1, 3)) (.next ([-3150000000000], [4950000000000]) (some (0, 1, 3)) (some (0, 1, 3))
      (.next ([-5625000000000], [6225000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.terminal (some
      (0, 1, 3)) (some (0, 1, 3)) (some (0, 1, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact excluded45_3
    · exact excluded45_4
    · exact excluded45_5
    · exact (hj rfl).elim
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

theorem excluded46_0 : ExcludedOn (model46.B 0 ++ [step46.q]) 9000000000000 (model46.caps 0)
    (model46.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6180000000000, 2220000000000], [180000000000,
      2220000000000]) (some (6, 0, 8)) (some (7, 0, 8)) (.next ([5625000000000], [375000000000])
      (some (7, 0, 8)) (some (7, 0, 8)) (.next ([5250000000000], [750000000000]) (some (7, 0, 8))
      (some (7, 0, 8)) (.next ([225000000000], [75000000000]) (some (7, 0, 8)) (some (7, 0, 8))
      (.next ([750000000000], [375000000000]) (some (7, 0, 8)) (some (7, 0, 8)) (.next
      ([3750000000000], [2250000000000]) (some (7, 0, 8)) (some (7, 0, 8)) (.next ([570000000000,
      -2220000000000], [360000000000, 4440000000000]) (some (7, 0, 8)) (some (7, 0, 8)) (.next
      ([1125000000000], [1050000000000]) (some (7, 0, 8)) (some (7, 0, 8)) (.next ([3390000000000,
      -4440000000000], [3180000000000, 2220000000000]) (some (7, 0, 8)) (some (7, 1, 8)) (.next
      ([4500000000000], [4425000000000]) (some (7, 1, 8)) (some (7, 1, 8)) (.next ([3375000000000],
      [3375000000000]) (some (7, 1, 8)) (some (7, 1, 8)) (.next ([1110000000000, 4440000000000],
      [1245000000000, -2220000000000]) (some (7, 1, 8)) (some (7, 8, 8)) (.next ([300000000000],
      [375000000000]) (some (7, 8, 8)) (some (7, 8, 8)) (.next ([3750000000000], [5700000000000])
      (some (7, 8, 8)) (some (7, 8, 8)) (.next ([3225000000000], [4950000000000]) (some (7, 8, 4))
      (some (7, 8, 4)) (.next ([3675000000000], [6000000000000]) (some (7, 8, 4)) (some (7, 8, 4))
      (.next ([2925000000000], [5175000000000]) (some (7, 8, 4)) (some (7, 8, 4))
      fan46Owner0Part1)))))))))))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded46_2 : ExcludedOn (model46.B 2 ++ [step46.q]) 9000000000000 (model46.caps 2)
    (model46.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_3 : ExcludedOn (model46.B 3 ++ [step46.q]) 9000000000000 (model46.caps 3)
    (model46.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_4 : ExcludedOn (model46.B 4 ++ [step46.q]) 9000000000000 (model46.caps 4)
    (model46.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_5 : ExcludedOn (model46.B 5 ++ [step46.q]) 9000000000000 (model46.caps 5)
    (model46.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_6 : ExcludedOn (model46.B 6 ++ [step46.q]) 9000000000000 (model46.caps 6)
    (model46.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000], [375000000000]) (some (0, 2, 4))
      (some (0, 2, 5)) (.next ([6000000000000], [750000000000, 9000000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([2587500000000], [412500000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([3337500000000], [787500000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([5625000000000], [1875000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([4500000000000], [1912500000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([750000000000],
      [375000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([2625000000000], [1875000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([4125000000000], [3000000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([2250000000000, 9000000000000], [2250000000000, 9000000000000]) (some
      (0, 2, 5)) (some (0, 2, 5)) (.next ([3750000000000], [4125000000000]) (some (0, 2, 5)) (some
      (0, 2, 5)) (.next ([2250000000000, -9000000000000], [2625000000000, 9000000000000]) (some (0,
      2, 5)) (some (0, 2, 5)) (.next ([1875000000000, 9000000000000], [2625000000000,
      -9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([1500000000000, 0], [2250000000000,
      -9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([2250000000000, -9000000000000],
      [4162500000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([1125000000000],
      [3000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([1500000000000], [4500000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([750000000000], [4125000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([375000000000, 0], [3000000000000, -9000000000000]) (some (0, 2, 5))
      (some (0, 2, 7)) fan46Owner6Part0)))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded46_7 : ExcludedOn (model46.B 7 ++ [step46.q]) 9000000000000 (model46.caps 7)
    (model46.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_8 : ExcludedOn (model46.B 8 ++ [step46.q]) 9000000000000 (model46.caps 8)
    (model46.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded46_9 : ExcludedOn (model46.B 9 ++ [step46.q]) 9000000000000 (model46.caps 9)
    (model46.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked46 : StepValid model46 9000000000000 step46 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded46_0
    · exact (hj rfl).elim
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
  refine exclude_checkpoint (.pair 0 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_2 : ExcludedOn (model47.B 2 ++ [step47.q]) 9000000000000 (model47.caps 2)
    (model47.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_3 : ExcludedOn (model47.B 3 ++ [step47.q]) 9000000000000 (model47.caps 3)
    (model47.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_4 : ExcludedOn (model47.B 4 ++ [step47.q]) 9000000000000 (model47.caps 4)
    (model47.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_5 : ExcludedOn (model47.B 5 ++ [step47.q]) 9000000000000 (model47.caps 5)
    (model47.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_6 : ExcludedOn (model47.B 6 ++ [step47.q]) 9000000000000 (model47.caps 6)
    (model47.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000], [375000000000]) (some (0, 2, 4))
      (some (0, 2, 7)) (.next ([6000000000000], [750000000000, 9000000000000]) (some (0, 2, 7))
      (some (0, 2, 7)) (.next ([2587500000000], [412500000000]) (some (0, 2, 7)) (some (0, 2, 7))
      (.next ([3337500000000], [787500000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
      ([5625000000000], [1875000000000, 9000000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
      ([6000000000000], [2325000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([4500000000000],
      [1912500000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([750000000000], [375000000000])
      (some (0, 2, 7)) (some (0, 2, 7)) (.next ([5625000000000], [3450000000000]) (some (0, 2, 7))
      (some (0, 2, 7)) (.next ([2250000000000, 9000000000000], [2250000000000, 9000000000000]) (some
      (0, 2, 7)) (some (0, 2, 7)) (.next ([2250000000000, -9000000000000], [2625000000000,
      9000000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([1875000000000, 9000000000000],
      [2625000000000, -9000000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([1500000000000, 0],
      [2250000000000, -9000000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([2250000000000,
      9000000000000], [3825000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([2250000000000,
      -9000000000000], [4162500000000, 9000000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
      ([1125000000000], [3000000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([1500000000000],
      [4500000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([750000000000], [4125000000000])
      (some (0, 2, 7)) (some (0, 2, 7)) (.next ([675000000000], [4200000000000]) (some (0, 2, 7))
      (some (0, 2, 7)) (.next ([375000000000, 0], [3000000000000, -9000000000000]) (some (0, 2, 7))
      (some (0, 2, 7)) (.next ([675000000000], [5737500000000]) (some (0, 2, 7)) (some (0, 3, 7))
      (.next ([337500000000, 9000000000000], [4162500000000, -9000000000000]) (some (0, 3, 7)) (some
      (0, 3, 7)) (.next ([375000000000], [5250000000000]) (some (0, 3, 7)) (some (0, 3, 7))
      fan47Owner6Part0)))))))))))))))))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded47_7 : ExcludedOn (model47.B 7 ++ [step47.q]) 9000000000000 (model47.caps 7)
    (model47.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_8 : ExcludedOn (model47.B 8 ++ [step47.q]) 9000000000000 (model47.caps 8)
    (model47.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded47_9 : ExcludedOn (model47.B 9 ++ [step47.q]) 9000000000000 (model47.caps 9)
    (model47.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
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

end Sint250000260000
end ConwaySoifer.Simplified.Certificates
