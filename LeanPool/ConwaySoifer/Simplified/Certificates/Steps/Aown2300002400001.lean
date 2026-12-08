/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs
import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown230000240000

/-!
# Aown 230000 240000 1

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown230000240000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown230000240000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part0 : FanWitness := (.next ([-315000000000], [660000000000]) (some (0, 6, 12)) (some
    (0, 6, 12)) (.next ([-4680000000000], [9690000000000]) (some (0, 6, 12)) (some (1, 6, 12))
    (.next ([-4139400000000, -2280000000000], [8475600000000, -2280000000000]) (some (1, 6, 12))
    (some (1, 6, 12)) (.next ([-4680000000000], [9375000000000]) (some (1, 6, 12)) (some (1, 6, 12))
    (.next ([-375000000000], [750000000000]) (some (1, 6, 12)) (some (1, 12, 12)) (.next
    ([-150000000000], [285000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-210000000000],
    [375000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1214400000000, -2280000000000],
    [2113800000000, 4560000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1185000000000],
    [1935000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-690000000000], [1065000000000])
    (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1275000000000], [1965000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-60000000000], [90000000000]) (some (1, 12, 12)) (some (1, 12,
    12)) (.next ([-1065000000000], [1590000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1424400000000, -2280000000000], [1948800000000, 4560000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1048800000000, -4560000000000], [1424400000000, 2280000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-525000000000], [690000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1350000000000], [1725000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1590000000000], [1965000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1440000000000], [1755000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1065000000000], [1275000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1559400000000, -2280000000000], [1798800000000, 4560000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1423800000000, -4560000000000], [1589400000000, 2280000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-375000000000], [405000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1350000000000], [1410000000000]) (some (1, 12, 12)) (some (2, 12, 12))
    (.terminal (some (2, 12, 12)) (some (2, 12, 12)) (some (2, 12, 12)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part1 : FanWitness := (.next ([165600000000, -2280000000000], [1423800000000,
    4560000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([30000000000], [375000000000])
    (some (11, 5, 12)) (some (11, 5, 12)) (.next ([60000000000], [1350000000000]) (some (11, 5, 12))
    (some (11, 5, 12)) (.next ([0], [1440000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([-149400000000, -2280000000000], [1738800000000, 4560000000000]) (some (0, 5, 12)) (some (0, 6,
    12)) (.next ([-150000000000], [1185000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-315000000000], [1755000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-135000000000],
    [750000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-375600000000, 2280000000000],
    [1424400000000, 2280000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-524400000000,
    -2280000000000], [1948800000000, 4560000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-285000000000], [1035000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2566200000000,
    4560000000000], [8475600000000, -2280000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-345000000000], [1125000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2925000000000],
    [9375000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-315000000000], [975000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-525000000000], [1590000000000]) (some (0, 6, 12))
    (some (0, 6, 12)) (.next ([-3240000000000], [9690000000000]) (some (0, 6, 12)) (some (0, 6, 12))
    (.next ([-510600000000, 2280000000000], [1274400000000, 2280000000000]) (some (0, 6, 12)) (some
    (0, 6, 12)) (.next ([-899400000000, -2280000000000], [2113800000000, 4560000000000]) (some (0,
    6, 12)) (some (0, 6, 12)) (.next ([-4305000000000], [10065000000000]) (some (0, 6, 12)) (some
    (0, 6, 12)) (.next ([-165000000000], [375000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-4515000000000], [9900000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-660000000000],
    [1440000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-4650000000000], [9750000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) fan9Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part2 : FanWitness := (.next ([5385000000000], [4515000000000]) (some (10, 2, 12))
    (some (10, 3, 12)) (.next ([780000000000], [660000000000]) (some (10, 3, 12)) (some (10, 3, 12))
    (.next ([5100000000000], [4650000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next
    ([345000000000], [315000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next ([5010000000000],
    [4680000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next ([4336200000000, -4560000000000],
    [4139400000000, 2280000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next ([4695000000000],
    [4680000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next ([375000000000], [375000000000])
    (some (10, 3, 12)) (some (10, 3, 12)) (.next ([135000000000], [150000000000]) (some (10, 3, 12))
    (some (10, 3, 12)) (.next ([165000000000], [210000000000]) (some (10, 3, 12)) (some (10, 4, 12))
    (.next ([899400000000, 2280000000000], [1214400000000, 2280000000000]) (some (10, 4, 12)) (some
    (11, 4, 12)) (.next ([750000000000], [1185000000000]) (some (11, 4, 12)) (some (11, 4, 12))
    (.next ([375000000000], [690000000000]) (some (11, 4, 12)) (some (11, 4, 12)) (.next
    ([690000000000], [1275000000000]) (some (11, 4, 12)) (some (11, 4, 12)) (.next ([30000000000],
    [60000000000]) (some (11, 4, 12)) (some (11, 4, 12)) (.next ([525000000000], [1065000000000])
    (some (11, 4, 12)) (some (11, 5, 12)) (.next ([524400000000, 2280000000000], [1424400000000,
    2280000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([375600000000, -2280000000000],
    [1048800000000, 4560000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([165000000000],
    [525000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([375000000000], [1350000000000])
    (some (11, 5, 12)) (some (11, 5, 12)) (.next ([375000000000], [1590000000000]) (some (11, 5,
    12)) (some (11, 5, 12)) (.next ([315000000000], [1440000000000]) (some (11, 5, 12)) (some (11,
    5, 12)) (.next ([210000000000], [1065000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([239400000000, 2280000000000], [1559400000000, 2280000000000]) (some (11, 5, 12)) (some (11, 5,
    12)) fan9Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan10Owner0Part0 : FanWitness := (.next ([-358800000000, -4560000000000], [899400000000,
    2280000000000]) (some (0, 12, 12)) (some (0, 12, 12)) (.next ([-165000000000], [375000000000])
    (some (0, 12, 12)) (some (0, 12, 12)) (.next ([-660000000000], [1440000000000]) (some (0, 12,
    12)) (some (0, 12, 12)) (.next ([-315000000000], [660000000000]) (some (0, 12, 12)) (some (0,
    12, 12)) (.next ([-375000000000], [750000000000]) (some (0, 12, 12)) (some (1, 12, 12)) (.next
    ([-150000000000], [285000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-210000000000],
    [375000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1214400000000, -2280000000000],
    [2113800000000, 4560000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1185000000000],
    [1935000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-690000000000], [1065000000000])
    (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1275000000000], [1965000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-60000000000], [90000000000]) (some (1, 12, 12)) (some (1, 12,
    12)) (.next ([-1065000000000], [1590000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1424400000000, -2280000000000], [1948800000000, 4560000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1048800000000, -4560000000000], [1424400000000, 2280000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-525000000000], [690000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1350000000000], [1725000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1590000000000], [1965000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1440000000000], [1755000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1065000000000], [1275000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1559400000000, -2280000000000], [1798800000000, 4560000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1423800000000, -4560000000000], [1589400000000, 2280000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-375000000000], [405000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1350000000000], [1410000000000]) (some (1, 12, 12)) (some (2, 12, 12))
    (.terminal (some (2, 12, 12)) (some (2, 12, 12)) (some (2, 12, 12)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan10Owner0Part1 : FanWitness := (.next ([60000000000], [1350000000000]) (some (11, 5, 12))
    (some (11, 5, 12)) (.next ([0], [1440000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([-149400000000, -2280000000000], [1738800000000, 4560000000000]) (some (0, 5, 12)) (some (0, 6,
    12)) (.next ([-150000000000], [1185000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-1366200000000, 4560000000000], [8100600000000, -2280000000000]) (some (0, 6, 12)) (some (0,
    6, 12)) (.next ([-1515000000000], [8625000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-315000000000], [1755000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-135000000000],
    [750000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-1725000000000], [9000000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2040000000000], [9315000000000]) (some (0, 6, 12))
    (some (0, 6, 12)) (.next ([-1890600000000, 2280000000000], [7576200000000, -4560000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-524400000000, -2280000000000], [1948800000000,
    4560000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-285000000000], [1035000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2700000000000], [9660000000000]) (some (0, 6, 12))
    (some (0, 6, 12)) (.next ([-345000000000], [1125000000000]) (some (0, 6, 12)) (some (0, 6, 12))
    (.next ([-3105000000000], [9690000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-315000000000], [975000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-525000000000],
    [1590000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-3315000000000], [9525000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2939400000000, -2280000000000], [8100600000000,
    -2280000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-3450000000000], [9375000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-3480000000000], [9315000000000]) (some (0, 6, 12))
    (some (0, 6, 12)) (.next ([-3480000000000], [9000000000000]) (some (0, 6, 12)) (some (0, 6, 12))
    (.next ([-809400000000, -2280000000000], [2083800000000, 4560000000000]) (some (0, 6, 12)) (some
    (0, 12, 12)) fan10Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan10Owner0Part2 : FanWitness := (.next ([1274400000000, 2280000000000], [809400000000,
    2280000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next ([540600000000, -2280000000000],
    [358800000000, 4560000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next ([210000000000],
    [165000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next ([780000000000], [660000000000])
    (some (10, 2, 12)) (some (10, 3, 12)) (.next ([345000000000], [315000000000]) (some (10, 3, 12))
    (some (10, 3, 12)) (.next ([375000000000], [375000000000]) (some (10, 3, 12)) (some (10, 3, 12))
    (.next ([135000000000], [150000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next
    ([165000000000], [210000000000]) (some (10, 3, 12)) (some (10, 4, 12)) (.next ([899400000000,
    2280000000000], [1214400000000, 2280000000000]) (some (10, 4, 12)) (some (11, 4, 12)) (.next
    ([750000000000], [1185000000000]) (some (11, 4, 12)) (some (11, 4, 12)) (.next ([375000000000],
    [690000000000]) (some (11, 4, 12)) (some (11, 4, 12)) (.next ([690000000000], [1275000000000])
    (some (11, 4, 12)) (some (11, 4, 12)) (.next ([30000000000], [60000000000]) (some (11, 4, 12))
    (some (11, 4, 12)) (.next ([525000000000], [1065000000000]) (some (11, 4, 12)) (some (11, 5,
    12)) (.next ([524400000000, 2280000000000], [1424400000000, 2280000000000]) (some (11, 5, 12))
    (some (11, 5, 12)) (.next ([375600000000, -2280000000000], [1048800000000, 4560000000000]) (some
    (11, 5, 12)) (some (11, 5, 12)) (.next ([165000000000], [525000000000]) (some (11, 5, 12)) (some
    (11, 5, 12)) (.next ([375000000000], [1350000000000]) (some (11, 5, 12)) (some (11, 5, 12))
    (.next ([375000000000], [1590000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([315000000000], [1440000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([210000000000],
    [1065000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([239400000000, 2280000000000],
    [1559400000000, 2280000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([165600000000,
    -2280000000000], [1423800000000, 4560000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([30000000000], [375000000000]) (some (11, 5, 12)) (some (11, 5, 12))
    fan10Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part0 : FanWitness := (.next ([-899400000000, -2280000000000], [2113800000000,
    4560000000000]) (some (0, 12, 12)) (some (0, 12, 12)) (.next ([-165000000000], [375000000000])
    (some (0, 12, 12)) (some (0, 12, 12)) (.next ([-660000000000], [1440000000000]) (some (0, 12,
    12)) (some (0, 12, 12)) (.next ([-315000000000], [660000000000]) (some (0, 12, 12)) (some (0,
    12, 12)) (.next ([-375000000000], [750000000000]) (some (0, 12, 12)) (some (1, 12, 12)) (.next
    ([-150000000000], [285000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-210000000000],
    [375000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1214400000000, -2280000000000],
    [2113800000000, 4560000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1185000000000],
    [1935000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-690000000000], [1065000000000])
    (some (1, 12, 12)) (some (1, 12, 12)) (.next ([-1275000000000], [1965000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-60000000000], [90000000000]) (some (1, 12, 12)) (some (1, 12,
    12)) (.next ([-1065000000000], [1590000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1424400000000, -2280000000000], [1948800000000, 4560000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1048800000000, -4560000000000], [1424400000000, 2280000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-525000000000], [690000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1350000000000], [1725000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1590000000000], [1965000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1440000000000], [1755000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1065000000000], [1275000000000]) (some (1, 12, 12)) (some (1, 12, 12)) (.next
    ([-1559400000000, -2280000000000], [1798800000000, 4560000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1423800000000, -4560000000000], [1589400000000, 2280000000000]) (some (1, 12,
    12)) (some (1, 12, 12)) (.next ([-375000000000], [405000000000]) (some (1, 12, 12)) (some (1,
    12, 12)) (.next ([-1350000000000], [1410000000000]) (some (1, 12, 12)) (some (2, 12, 12))
    (.terminal (some (2, 12, 12)) (some (2, 12, 12)) (some (2, 12, 12)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part1 : FanWitness := (.next ([165600000000, -2280000000000], [1423800000000,
    4560000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([30000000000], [375000000000])
    (some (11, 5, 12)) (some (11, 5, 12)) (.next ([60000000000], [1350000000000]) (some (11, 5, 12))
    (some (11, 5, 12)) (.next ([0], [1440000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([-149400000000, -2280000000000], [1738800000000, 4560000000000]) (some (0, 5, 12)) (some (0, 6,
    12)) (.next ([-1021200000000, 4560000000000], [7920600000000, -2280000000000]) (some (0, 6, 12))
    (some (0, 6, 12)) (.next ([-1170000000000], [8445000000000]) (some (0, 6, 12)) (some (0, 6, 12))
    (.next ([-1380000000000], [8820000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-315000000000], [1755000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-135000000000],
    [750000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-1695000000000], [9135000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-1545600000000, 2280000000000], [7396200000000,
    -4560000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2355000000000], [9480000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-524400000000, -2280000000000], [1948800000000,
    4560000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-285000000000], [1035000000000])
    (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2760000000000], [9510000000000]) (some (0, 6, 12))
    (some (0, 6, 12)) (.next ([-345000000000], [1125000000000]) (some (0, 6, 12)) (some (0, 6, 12))
    (.next ([-2970000000000], [9345000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-315000000000], [975000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-2594400000000,
    -2280000000000], [7920600000000, -2280000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-3105000000000], [9195000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-3135000000000], [9135000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next
    ([-3135000000000], [8820000000000]) (some (0, 6, 12)) (some (0, 6, 12)) (.next ([-510600000000,
    2280000000000], [1274400000000, 2280000000000]) (some (0, 6, 12)) (some (0, 12, 12))
    fan11Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan11Owner0Part2 : FanWitness := (.next ([6000000000000], [3135000000000]) (some (10, 2, 12))
    (some (10, 2, 12)) (.next ([5685000000000], [3135000000000]) (some (10, 2, 12)) (some (10, 2,
    12)) (.next ([763800000000, 4560000000000], [510600000000, -2280000000000]) (some (10, 2, 12))
    (some (10, 2, 12)) (.next ([1214400000000, 2280000000000], [899400000000, 2280000000000]) (some
    (10, 2, 12)) (some (10, 2, 12)) (.next ([210000000000], [165000000000]) (some (10, 2, 12)) (some
    (10, 2, 12)) (.next ([780000000000], [660000000000]) (some (10, 2, 12)) (some (10, 3, 12))
    (.next ([345000000000], [315000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next
    ([375000000000], [375000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next ([135000000000],
    [150000000000]) (some (10, 3, 12)) (some (10, 3, 12)) (.next ([165000000000], [210000000000])
    (some (10, 3, 12)) (some (10, 4, 12)) (.next ([899400000000, 2280000000000], [1214400000000,
    2280000000000]) (some (10, 4, 12)) (some (11, 4, 12)) (.next ([750000000000], [1185000000000])
    (some (11, 4, 12)) (some (11, 4, 12)) (.next ([375000000000], [690000000000]) (some (11, 4, 12))
    (some (11, 4, 12)) (.next ([690000000000], [1275000000000]) (some (11, 4, 12)) (some (11, 4,
    12)) (.next ([30000000000], [60000000000]) (some (11, 4, 12)) (some (11, 4, 12)) (.next
    ([525000000000], [1065000000000]) (some (11, 4, 12)) (some (11, 5, 12)) (.next ([524400000000,
    2280000000000], [1424400000000, 2280000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([375600000000, -2280000000000], [1048800000000, 4560000000000]) (some (11, 5, 12)) (some (11,
    5, 12)) (.next ([165000000000], [525000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next
    ([375000000000], [1350000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([375000000000],
    [1590000000000]) (some (11, 5, 12)) (some (11, 5, 12)) (.next ([315000000000], [1440000000000])
    (some (11, 5, 12)) (some (11, 5, 12)) (.next ([210000000000], [1065000000000]) (some (11, 5,
    12)) (some (11, 5, 12)) (.next ([239400000000, 2280000000000], [1559400000000, 2280000000000])
    (some (11, 5, 12)) (some (11, 5, 12)) fan11Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan15Owner2Part0 : FanWitness := (.next ([375000000000], [825000000000]) (some (0, 1, 2)) (some
    (0, 1, 2)) (.next ([885000000000], [4140000000000]) (some (0, 1, 2)) (some (0, 1, 3)) (.next
    ([906000000000], [6024000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([726000000000],
    [5859000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([351000000000], [5034000000000])
    (some (0, 1, 3)) (some (0, 1, 3)) (.next ([351000000000, 0], [6579000000000, -9000000000000])
    (some (0, 1, 3)) (some (0, 1, 4)) (.next ([0, 0], [2421000000000, 9000000000000]) (some (0, 1,
    4)) (some (0, 1, 4)) (.next ([-9000000000], [4500000000000]) (some (0, 1, 4)) (some (0, 1, 4))
    (.next ([-1515000000000, -9000000000000], [8445000000000, 9000000000000]) (some (0, 1, 4)) (some
    (0, 1, 4)) (.next ([-1695000000000, -9000000000000], [8280000000000, 9000000000000]) (some (0,
    1, 4)) (some (0, 1, 4)) (.next ([-2070000000000, -9000000000000], [9000000000000, 0]) (some (0,
    1, 4)) (some (0, 1, 4)) (.next ([-2070000000000, -9000000000000], [7455000000000,
    9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-165000000000], [345000000000]) (some
    (0, 1, 4)) (some (0, 1, 4)) (.next ([-2430000000000, -9000000000000], [4500000000000]) (some (0,
    1, 4)) (some (0, 1, 4)) (.next ([-3585000000000], [6015000000000]) (some (0, 1, 4)) (some (5, 1,
    4)) (.next ([-4140000000000, 0], [6570000000000, -9000000000000]) (some (5, 1, 4)) (some (5, 1,
    4)) (.next ([-990000000000], [1545000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
    ([-3765000000000], [5850000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-825000000000],
    [1200000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-4140000000000], [5025000000000])
    (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-6024000000000], [6930000000000]) (some (5, 1, 4))
    (some (5, 1, 4)) (.next ([-5859000000000], [6585000000000]) (some (5, 1, 4)) (some (5, 1, 4))
    (.next ([-5034000000000], [5385000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
    ([-6579000000000, 9000000000000], [6930000000000, -9000000000000]) (some (5, 1, 4)) (some (5, 1,
    4)) (.terminal (some (5, 1, 4)) (some (5, 1, 0)) (some (5, 1, 4)))))))))))))))))))))))))))

theorem excluded8_1 : ExcludedOn (model8.B 1 ++ [step8.q]) 9000000000000 (model8.caps 1) (model8.ord
    1) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_2 : ExcludedOn (model8.B 2 ++ [step8.q]) 9000000000000 (model8.caps 2) (model8.ord
    2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_3 : ExcludedOn (model8.B 3 ++ [step8.q]) 9000000000000 (model8.caps 3) (model8.ord
    3) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_4 : ExcludedOn (model8.B 4 ++ [step8.q]) 9000000000000 (model8.caps 4) (model8.ord
    4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded8_5 : ExcludedOn (model8.B 5 ++ [step8.q]) 9000000000000 (model8.caps 5) (model8.ord
    5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6555000000000, -9000000000000], [1380000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([2070000000000, 9000000000000],
      [2070000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2760000000000,
      9000000000000], [5865000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next
      ([690000000000], [7935000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [2070000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1380000000000,
      -9000000000000], [7935000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-2070000000000,
      -9000000000000], [4140000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-5865000000000, 9000000000000], [8625000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-7935000000000], [8625000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded8_6 : ExcludedOn (model8.B 6 ++ [step8.q]) 9000000000000 (model8.caps 6) (model8.ord
    6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7935000000000], [375000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([5865000000000, -9000000000000], [2445000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1695000000000, 9000000000000],
      [6240000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [2070000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-375000000000],
      [8310000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2445000000000, -9000000000000],
      [8310000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2070000000000, -9000000000000],
      [4140000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-6240000000000,
      9000000000000], [7935000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([1589400000000, 2280000000000], [149400000000,
      2280000000000]) (some (12, 2, 12)) (some (12, 2, 12)) (.next ([1035000000000], [150000000000])
      (some (12, 2, 12)) (some (12, 2, 12)) (.next ([1440000000000], [315000000000]) (some (12, 2,
      12)) (some (12, 2, 12)) (.next ([615000000000], [135000000000]) (some (12, 2, 12)) (some (12,
      2, 12)) (.next ([1048800000000, 4560000000000], [375600000000, -2280000000000]) (some (12, 2,
      12)) (some (12, 2, 12)) (.next ([1424400000000, 2280000000000], [524400000000, 2280000000000])
      (some (12, 2, 12)) (some (12, 2, 12)) (.next ([750000000000], [285000000000]) (some (12, 2,
      12)) (some (12, 2, 12)) (.next ([5909400000000, 2280000000000], [2566200000000,
      -4560000000000]) (some (12, 2, 12)) (some (12, 2, 12)) (.next ([780000000000], [345000000000])
      (some (9, 2, 12)) (some (9, 2, 12)) (.next ([6450000000000], [2925000000000]) (some (9, 2,
      12)) (some (9, 2, 12)) (.next ([660000000000], [315000000000]) (some (9, 2, 12)) (some (9, 2,
      12)) (.next ([1065000000000], [525000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6450000000000], [3240000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([763800000000, 4560000000000], [510600000000, -2280000000000]) (some (10, 2, 12)) (some (10,
      2, 12)) (.next ([1214400000000, 2280000000000], [899400000000, 2280000000000]) (some (10, 2,
      12)) (some (10, 2, 12)) (.next ([5760000000000], [4305000000000]) (some (10, 2, 12)) (some
      (10, 2, 12)) (.next ([210000000000], [165000000000]) (some (10, 2, 12)) (some (10, 2, 12))
      fan9Owner0Part2))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded9_1 : ExcludedOn (model9.B 1 ++ [step9.q]) 9000000000000 (model9.caps 1) (model9.ord
    1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3615000000000], [885000000000]) none none (.next
      ([2070000000000, 9000000000000], [2070000000000, 9000000000000]) none none (.next
      ([2070000000000, 9000000000000], [2430000000000, -9000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([2070000000000, 9000000000000], [3615000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([0, 0], [1545000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-885000000000], [4500000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2070000000000,
      -9000000000000], [4140000000000, 18000000000000]) (some (3, 1, 2)) none (.next
      ([-2430000000000, 9000000000000], [4500000000000, 0]) none none (.next ([-3615000000000],
      [5685000000000, 9000000000000]) none none (.terminal none none none))))))))))) (den :=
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
  apply ExclusionHint.sound (.witnessedFan (.next ([3615000000000], [3315000000000, -9000000000000])
      (some (2, 0, 1)) (some (3, 0, 2)) (.next ([3615000000000], [5385000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([2070000000000, 9000000000000], [4860000000000, -18000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2070000000000, 9000000000000], [6930000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1545000000000, -9000000000000],
      [5385000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [6930000000000,
      -9000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([-3315000000000, 9000000000000],
      [6930000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5385000000000],
      [9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4860000000000, 18000000000000],
      [6930000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-6930000000000,
      9000000000000], [9000000000000, 0]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-5385000000000,
      0], [6930000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1,
      2)) (some (0, 1, 2)) (some (4, 1, 2))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([1589400000000, 2280000000000], [149400000000,
      2280000000000]) (some (12, 2, 12)) (some (12, 2, 12)) (.next ([1035000000000], [150000000000])
      (some (12, 2, 12)) (some (12, 2, 12)) (.next ([6734400000000, 2280000000000], [1366200000000,
      -4560000000000]) (some (12, 2, 12)) (some (12, 2, 12)) (.next ([7110000000000],
      [1515000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([1440000000000], [315000000000])
      (some (9, 2, 12)) (some (9, 2, 12)) (.next ([615000000000], [135000000000]) (some (9, 2, 12))
      (some (9, 2, 12)) (.next ([7275000000000], [1725000000000]) (some (9, 2, 12)) (some (9, 2,
      12)) (.next ([7275000000000], [2040000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next
      ([5685600000000, -2280000000000], [1890600000000, -2280000000000]) (some (9, 2, 12)) (some (9,
      2, 12)) (.next ([1424400000000, 2280000000000], [524400000000, 2280000000000]) (some (9, 2,
      12)) (some (9, 2, 12)) (.next ([750000000000], [285000000000]) (some (9, 2, 12)) (some (9, 2,
      12)) (.next ([6960000000000], [2700000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next
      ([780000000000], [345000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([6585000000000],
      [3105000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([660000000000], [315000000000])
      (some (10, 2, 12)) (some (10, 2, 12)) (.next ([1065000000000], [525000000000]) (some (10, 2,
      12)) (some (10, 2, 12)) (.next ([6210000000000], [3315000000000]) (some (10, 2, 12)) (some
      (10, 2, 12)) (.next ([5161200000000, -4560000000000], [2939400000000, 2280000000000]) (some
      (10, 2, 12)) (some (10, 2, 12)) (.next ([5925000000000], [3450000000000]) (some (10, 2, 12))
      (some (10, 2, 12)) (.next ([5835000000000], [3480000000000]) (some (10, 2, 12)) (some (10, 2,
      12)) (.next ([5520000000000], [3480000000000]) (some (10, 2, 12)) (some (10, 2, 12))
      fan10Owner0Part2))))))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded10_1 : ExcludedOn (model10.B 1 ++ [step10.q]) 9000000000000 (model10.caps 1)
    (model10.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2790000000000], [2085000000000]) none none
      (.next ([2070000000000, 9000000000000], [2070000000000, 9000000000000]) none none (.next
      ([2070000000000, 9000000000000], [2430000000000, -9000000000000]) none none (.next
      ([1695000000000, 9000000000000], [2790000000000]) none none (.next ([0], [6570000000000,
      9000000000000]) none none (.next ([-2085000000000], [4875000000000]) (some (3, 1, 2)) none
      (.next ([-2070000000000, -9000000000000], [4140000000000, 18000000000000]) none none (.next
      ([-2430000000000, 9000000000000], [4500000000000, 0]) none none (.next ([-2790000000000],
      [4485000000000, 9000000000000]) none none (.terminal none none none))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([345000000000, -9000000000000], [375000000000,
      0]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2790000000000], [4515000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2070000000000, 9000000000000],
      [4860000000000, -18000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2790000000000],
      [6585000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2070000000000, 9000000000000],
      [6930000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([720000000000,
      -9000000000000], [6585000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [6930000000000, -9000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([-375000000000, 0],
      [720000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4515000000000,
      9000000000000], [7305000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-4860000000000, 18000000000000], [6930000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-6585000000000], [9375000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-6930000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-6585000000000, 0], [7305000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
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
  apply ExclusionHint.sound (.witnessedFan (.next ([1589400000000, 2280000000000], [149400000000,
      2280000000000]) (some (12, 2, 12)) (some (12, 2, 12)) (.next ([6899400000000, 2280000000000],
      [1021200000000, -4560000000000]) (some (12, 2, 12)) (some (12, 2, 12)) (.next
      ([7275000000000], [1170000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next
      ([7440000000000], [1380000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next
      ([1440000000000], [315000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([615000000000],
      [135000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([7440000000000], [1695000000000])
      (some (9, 2, 12)) (some (9, 2, 12)) (.next ([5850600000000, -2280000000000], [1545600000000,
      -2280000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([7125000000000], [2355000000000])
      (some (9, 2, 12)) (some (9, 2, 12)) (.next ([1424400000000, 2280000000000], [524400000000,
      2280000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([750000000000], [285000000000])
      (some (9, 2, 12)) (some (9, 2, 12)) (.next ([6750000000000], [2760000000000]) (some (9, 2,
      12)) (some (9, 2, 12)) (.next ([780000000000], [345000000000]) (some (9, 2, 12)) (some (9, 2,
      12)) (.next ([6375000000000], [2970000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next
      ([660000000000], [315000000000]) (some (9, 2, 12)) (some (9, 2, 12)) (.next ([5326200000000,
      -4560000000000], [2594400000000, 2280000000000]) (some (10, 2, 12)) (some (10, 2, 12)) (.next
      ([6090000000000], [3105000000000]) (some (10, 2, 12)) (some (10, 2, 12))
      fan11Owner0Part2))))))))))))))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded11_1 : ExcludedOn (model11.B 1 ++ [step11.q]) 9000000000000 (model11.caps 1)
    (model11.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([555000000000, -9000000000000], [0,
      9000000000000]) none none (.next ([2625000000000], [2430000000000]) none none (.next
      ([2070000000000, 9000000000000], [2070000000000, 9000000000000]) none none (.next
      ([2070000000000, 9000000000000], [2430000000000, -9000000000000]) none none (.next
      ([1515000000000, 9000000000000], [2625000000000]) none none (.next ([0], [6570000000000,
      9000000000000]) none none (.next ([0, -9000000000000], [555000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([-2430000000000], [5055000000000]) (some (3, 1, 2)) none (.next
      ([-2070000000000, -9000000000000], [4140000000000, 18000000000000]) none none (.next
      ([-2430000000000, 9000000000000], [4500000000000, 0]) none none (.next ([-2625000000000],
      [4140000000000, 9000000000000]) none none (.terminal none none none))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
  apply ExclusionHint.sound (.witnessedFan (.next ([555000000000, -9000000000000], [0,
      9000000000000]) (some (2, 4, 1)) (some (3, 4, 2)) (.next ([2625000000000], [4860000000000,
      -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2070000000000, 9000000000000],
      [4860000000000, -18000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2625000000000],
      [6930000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([2070000000000, 9000000000000],
      [6930000000000, -9000000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([555000000000,
      -9000000000000], [6930000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([0, 0],
      [6930000000000, -9000000000000]) (some (3, 4, 2)) (some (4, 4, 2)) (.next ([0,
      -9000000000000], [555000000000, 0]) (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-4860000000000,
      9000000000000], [7485000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-4860000000000, 18000000000000], [6930000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-6930000000000], [9555000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-6930000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-6930000000000, 0], [7485000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.terminal (some (4, 1, 2)) (some (4, 1, 2)) (some (4, 1, 2))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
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
    · exact excluded11_1
    · exact (hj rfl).elim
    · exact excluded11_3
    · exact excluded11_4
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
  refine exclude_checkpoint (.pair 0 12) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded12_2 : ExcludedOn (model12.B 2 ++ [step12.q]) 9000000000000 (model12.caps 2)
    (model12.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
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

theorem excluded12_7 : ExcludedOn (model12.B 7 ++ [step12.q]) 9000000000000 (model12.caps 7)
    (model12.ord 7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2130000000000, -9000000000000], [2070000000000,
      9000000000000]) (some (2, 0, 1)) (some (3, 0, 2)) (.next ([2070000000000, 9000000000000],
      [2730000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2070000000000,
      9000000000000], [4860000000000, -18000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next
      ([2070000000000, 9000000000000], [6930000000000, -9000000000000]) (some (3, 0, 2)) (some (3,
      0, 2)) (.next ([0, 0], [6930000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2))
      (.next ([-2070000000000, -9000000000000], [4200000000000]) (some (0, 0, 2)) (some (0, 0, 2))
      (.next ([-2730000000000, 9000000000000], [4800000000000, 0]) (some (0, 0, 2)) (some (0, 0, 2))
      (.next ([-4860000000000, 18000000000000], [6930000000000, -9000000000000]) (some (0, 0, 2))
      (some (0, 4, 2)) (.next ([-6930000000000, 9000000000000], [9000000000000, 0]) (some (0, 4, 2))
      (some (0, 4, 2)) (.terminal (some (0, 4, 2)) (some (0, 1, 2)) (some (0, 4, 2))))))))))))) (den
      := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
    · exact (hj rfl).elim
    · exact excluded12_2
    · exact excluded12_3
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
  refine exclude_checkpoint (.pair 0 12) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_1 : ExcludedOn (model13.B 1 ++ [step13.q]) 9000000000000 (model13.caps 1)
    (model13.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2070000000000, 9000000000000], [2070000000000,
      9000000000000]) none none (.next ([2070000000000, 9000000000000], [2730000000000,
      -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([2070000000000, 9000000000000],
      [3765000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0],
      [6870000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2070000000000,
      -9000000000000], [4140000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-2730000000000, 9000000000000], [4800000000000, 0]) (some (0, 1, 3)) (some (1, 1, 3)) (.next
      ([-3765000000000, 9000000000000], [5835000000000, 0]) (some (1, 1, 3)) (some (1, 1, 3))
      (.terminal (some (1, 1, 3)) none none))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded13_2 : ExcludedOn (model13.B 2 ++ [step13.q]) 9000000000000 (model13.caps 2)
    (model13.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded13_3 : ExcludedOn (model13.B 3 ++ [step13.q]) 9000000000000 (model13.caps 3)
    (model13.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded13_3
    · exact excluded13_4
    · exact excluded13_5
    · exact excluded13_6
    · exact (hj rfl).elim
    · exact excluded13_8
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
  refine exclude_checkpoint (.pair 0 12) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_1 : ExcludedOn (model14.B 1 ++ [step14.q]) 9000000000000 (model14.caps 1)
    (model14.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded14_3 : ExcludedOn (model14.B 3 ++ [step14.q]) 9000000000000 (model14.caps 3)
    (model14.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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
  apply ExclusionHint.sound (.witnessedFan (.next ([3165000000000], [5484000000000]) (some (2, 0,
      1)) (some (4, 0, 2)) (.next ([1095000000000, -9000000000000], [2070000000000, 9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([2070000000000, 9000000000000], [6930000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([351000000000, 0], [6579000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [6930000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5484000000000], [8649000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2070000000000, -9000000000000], [3165000000000])
      (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6930000000000, 9000000000000], [9000000000000, 0])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-6579000000000, 9000000000000], [6930000000000,
      -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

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
    · exact (hj rfl).elim
    · exact excluded14_3
    · exact excluded14_4
    · exact excluded14_5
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

theorem excluded15_1 : ExcludedOn (model15.B 1 ++ [step15.q]) 9000000000000 (model15.caps 1)
    (model15.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8640000000000], [300000000000]) none none (.next
      ([6570000000000, 9000000000000], [2070000000000, -9000000000000]) none none (.next
      ([2070000000000, 9000000000000], [2070000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([2070000000000, 9000000000000], [2730000000000, -9000000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([2430000000000, -9000000000000], [4140000000000, 0]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([0], [6870000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.next ([-300000000000], [8940000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-2070000000000, 9000000000000], [8640000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-2070000000000, -9000000000000], [4140000000000, 18000000000000]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-2730000000000, 9000000000000], [4800000000000, 0]) (some (3, 1, 2)) (some (3,
      1, 2)) (.next ([-4140000000000, 0], [6570000000000, -9000000000000]) (some (3, 1, 2)) (some
      (3, 1, 2)) (.terminal (some (3, 1, 2)) none none))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_2 : ExcludedOn (model15.B 2 ++ [step15.q]) 9000000000000 (model15.caps 2)
    (model15.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4491000000000], [9000000000]) (some (0, 5, 1))
      (some (0, 5, 1)) (.next ([6930000000000, 0], [1515000000000, 9000000000000]) (some (0, 5, 1))
      (some (0, 5, 1)) (.next ([6585000000000, 0], [1695000000000, 9000000000000]) (some (0, 5, 1))
      (some (0, 5, 1)) (.next ([6930000000000, -9000000000000], [2070000000000, 9000000000000])
      (some (0, 5, 1)) (some (0, 5, 1)) (.next ([5385000000000, 0], [2070000000000, 9000000000000])
      (some (0, 5, 1)) (some (0, 5, 1)) (.next ([180000000000], [165000000000]) (some (0, 5, 1))
      (some (0, 5, 1)) (.next ([2070000000000, -9000000000000], [2430000000000, 9000000000000])
      (some (0, 5, 1)) (some (0, 5, 2)) (.next ([2430000000000], [3585000000000]) (some (0, 5, 2))
      (some (0, 5, 2)) (.next ([2430000000000, -9000000000000], [4140000000000, 0]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([555000000000], [990000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([2085000000000], [3765000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      fan15Owner2Part0)))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded15_3 : ExcludedOn (model15.B 3 ++ [step15.q]) 9000000000000 (model15.caps 3)
    (model15.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4500000000000, 0], [2790000000000,
      -9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([2070000000000, 9000000000000],
      [2070000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 0, 3)) (.next ([4500000000000],
      [4860000000000]) (some (2, 0, 3)) (some (2, 0, 3)) (.next ([2430000000000, -9000000000000],
      [6930000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 0, 3)) (.next ([0], [2070000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([-2790000000000, 9000000000000],
      [7290000000000, -9000000000000]) (some (0, 3, 3)) (some (0, 3, 3)) (.next ([-2070000000000,
      -9000000000000], [4140000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-4860000000000], [9360000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-6930000000000,
      -9000000000000], [9360000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3,
      1)) (some (0, 3, 1)) (some (0, 3, 1))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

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
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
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

end Aown230000240000
end ConwaySoifer.Simplified.Certificates
