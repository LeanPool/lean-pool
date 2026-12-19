/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Certificates.Witness

/-! Exact fan data for Sext3300003400003. -/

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

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext330000340000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan25Owner4Part0 : FanWitness := (.next ([0], [3405000000000]) (some (6, 7, 3)) (some (6, 7, 3))
    (.next ([-30000000000], [5970000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next
    ([-1155000000000], [6501000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-915000000000],
    [4290000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-1545000000000], [5835000000000])
    (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-1920000000000], [6598875000000]) (some (0, 7, 3))
    (some (0, 7, 3)) (.next ([-2460000000000], [8400000000000]) (some (0, 7, 3)) (some (0, 7, 3))
    (.next ([-915000000000], [2565000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next
    ([-3585000000000], [8931000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-2565000000000],
    [5940000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-4350000000000], [9028875000000])
    (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-3405000000000], [6780000000000]) (some (0, 7, 3))
    (some (0, 7, 3)) (.next ([-594000000000], [1125000000000]) (some (0, 7, 3)) (some (0, 7, 3))
    (.next ([-3096000000000], [5346000000000]) (some (0, 7, 3)) (some (0, 7, 4)) (.next
    ([-5835000000000], [9210000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-2040000000000],
    [3096000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-1261125000000], [1890000000000])
    (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-3193875000000], [4678875000000]) (some (0, 7, 4))
    (some (0, 7, 4)) (.next ([-2565000000000], [3375000000000]) (some (0, 7, 4)) (some (0, 7, 4))
    (.next ([-3405000000000], [4290000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-667125000000], [765000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-1971000000000],
    [2250000000000]) (some (0, 7, 4)) (some (0, 7, 5)) (.next ([-1303875000000], [1485000000000])
    (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-2805000000000], [3193875000000]) (some (0, 7, 5))
    (some (0, 7, 6)) (.terminal (some (0, 7, 6)) (some (0, 7, 6)) (some (0, 7,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan26Owner4Part0 : FanWitness := (.next ([-1155000000000], [6501000000000]) (some (0, 1, 7))
    (some (0, 1, 7)) (.next ([-915000000000], [4290000000000]) (some (0, 1, 7)) (some (0, 1, 7))
    (.next ([-1080000000000], [4020000000000]) (some (0, 1, 7)) (some (0, 1, 7)) (.next
    ([-1920000000000], [6598875000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1674000000000],
    [5145000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-915000000000], [2565000000000])
    (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2341125000000], [5910000000000]) (some (0, 1, 3))
    (some (0, 1, 3)) (.next ([-3030000000000], [7020000000000]) (some (0, 1, 3)) (some (0, 1, 3))
    (.next ([-2565000000000], [5940000000000]) (some (0, 1, 3)) (some (0, 7, 3)) (.next
    ([-3645000000000], [7395000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-3405000000000],
    [6780000000000]) (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-594000000000], [1125000000000])
    (some (0, 7, 3)) (some (0, 7, 3)) (.next ([-3096000000000], [5346000000000]) (some (0, 7, 3))
    (some (0, 7, 4)) (.next ([-2040000000000], [3096000000000]) (some (0, 7, 4)) (some (0, 7, 4))
    (.next ([-1261125000000], [1890000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-3193875000000], [4678875000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-2565000000000],
    [3375000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-3405000000000], [4290000000000])
    (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-667125000000], [765000000000]) (some (0, 7, 4))
    (some (0, 7, 4)) (.next ([-1971000000000], [2250000000000]) (some (0, 7, 4)) (some (0, 7, 5))
    (.next ([-1303875000000], [1485000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next
    ([-2805000000000], [3193875000000]) (some (0, 7, 5)) (some (0, 7, 6)) (.next ([-2730000000000],
    [3105000000000]) (some (0, 7, 6)) (some (0, 7, 6)) (.next ([-7020000000000], [7395000000000])
    (some (0, 7, 6)) (some (0, 7, 6)) (.terminal (some (0, 7, 6)) (some (0, 7, 6)) (some (0, 7,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan26Owner4Part1 : FanWitness := (.next ([2940000000000], [1080000000000]) (some (6, 1, 7))
    (some (6, 1, 7)) (.next ([4678875000000], [1920000000000]) (some (6, 1, 7)) (some (6, 1, 7))
    (.next ([3471000000000], [1674000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([1650000000000], [915000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([3568875000000],
    [2341125000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([3990000000000], [3030000000000])
    (some (6, 1, 7)) (some (6, 1, 7)) (.next ([3375000000000], [2565000000000]) (some (6, 1, 7))
    (some (6, 1, 7)) (.next ([3750000000000], [3645000000000]) (some (6, 1, 7)) (some (6, 1, 7))
    (.next ([3375000000000], [3405000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([531000000000], [594000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([2250000000000],
    [3096000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([1056000000000], [2040000000000])
    (some (6, 1, 7)) (some (6, 1, 7)) (.next ([628875000000], [1261125000000]) (some (6, 1, 7))
    (some (6, 1, 7)) (.next ([1485000000000], [3193875000000]) (some (6, 1, 7)) (some (6, 1, 7))
    (.next ([810000000000], [2565000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([885000000000], [3405000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([97875000000],
    [667125000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([279000000000], [1971000000000]) (some
    (6, 1, 7)) (some (6, 1, 7)) (.next ([181125000000], [1303875000000]) (some (6, 1, 7)) (some (6,
    1, 7)) (.next ([388875000000], [2805000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([375000000000], [2730000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([375000000000],
    [7020000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([0], [3405000000000]) (some (6, 1,
    7)) (some (6, 1, 7)) (.next ([-30000000000], [5970000000000]) (some (0, 1, 7)) (some (0, 1, 7))
    fan26Owner4Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan28Owner2Part0 : FanWitness := (.next ([2115000000000], [135000000000]) (some (0, 5, 3)) (some
    (0, 5, 3)) (.next ([5220000000000, 9000000000000], [990000000000, -9000000000000]) (some (0, 5,
    3)) (some (0, 5, 3)) (.next ([3240000000000, -9000000000000], [720000000000, 9000000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([5700000000000, 9000000000000], [3300000000000,
    -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([2595000000000], [2445000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([2970000000000, 9000000000000], [2970000000000,
    9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([2250000000000], [3960000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([2730000000000], [6270000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([990000000000, -9000000000000], [2835000000000, 9000000000000]) (some
    (0, 5, 3)) (some (0, 5, 3)) (.next ([480000000000], [2310000000000]) (some (0, 5, 3)) (some (0,
    5, 3)) (.next ([135000000000], [3825000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([0,
    0], [2970000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-240000000000,
    -9000000000000], [6270000000000]) (some (0, 5, 3)) (some (0, 5, 4)) (.next ([-135000000000],
    [2250000000000]) (some (0, 5, 4)) (some (5, 5, 4)) (.next ([-990000000000, 9000000000000],
    [6210000000000, 0]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-720000000000, -9000000000000],
    [3960000000000]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-3300000000000, 9000000000000],
    [9000000000000, 0]) (some (5, 5, 4)) (some (5, 5, 4)) (.next ([-2445000000000], [5040000000000])
    (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-2970000000000, -9000000000000], [5940000000000,
    18000000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-3960000000000], [6210000000000])
    (some (5, 3, 4)) (some (5, 3, 4)) (.next ([-6270000000000], [9000000000000]) (some (5, 3, 4))
    (some (5, 3, 4)) (.next ([-2835000000000, -9000000000000], [3825000000000]) (some (5, 3, 4))
    (some (5, 3, 4)) (.next ([-2310000000000], [2790000000000]) (some (5, 3, 4)) (some (5, 3, 4))
    (.next ([-3825000000000], [3960000000000]) (some (5, 3, 4)) (some (5, 3, 4)) (.terminal (some
    (5, 3, 4)) (some (5, 3, 0)) (some (5, 3, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan28Owner4Part0 : FanWitness := (.next ([-165000000000], [3060000000000]) (some (0, 1, 7))
    (some (0, 1, 7)) (.next ([-1155000000000], [6501000000000]) (some (0, 1, 7)) (some (0, 1, 7))
    (.next ([-915000000000], [4290000000000]) (some (0, 1, 7)) (some (0, 1, 7)) (.next
    ([-1920000000000], [6598875000000]) (some (0, 1, 7)) (some (0, 1, 7)) (.next ([-2730000000000],
    [9000000000000]) (some (0, 1, 7)) (some (0, 1, 7)) (.next ([-915000000000], [2565000000000])
    (some (0, 1, 7)) (some (0, 1, 7)) (.next ([-2565000000000], [5940000000000]) (some (0, 1, 7))
    (some (0, 1, 7)) (.next ([-3405000000000], [6780000000000]) (some (0, 1, 7)) (some (0, 1, 7))
    (.next ([-594000000000], [1125000000000]) (some (0, 1, 7)) (some (0, 1, 7)) (.next
    ([-3096000000000], [5346000000000]) (some (0, 1, 7)) (some (0, 1, 7)) (.next ([-2730000000000],
    [4710000000000]) (some (0, 1, 7)) (some (0, 1, 7)) (.next ([-2040000000000], [3096000000000])
    (some (0, 1, 7)) (some (0, 1, 7)) (.next ([-1261125000000], [1890000000000]) (some (0, 1, 7))
    (some (0, 1, 7)) (.next ([-6135000000000], [9000000000000]) (some (0, 1, 7)) (some (0, 1, 7))
    (.next ([-3193875000000], [4678875000000]) (some (0, 1, 7)) (some (0, 7, 7)) (.next
    ([-2565000000000], [3375000000000]) (some (0, 7, 7)) (some (0, 7, 7)) (.next ([-3405000000000],
    [4290000000000]) (some (0, 7, 7)) (some (0, 7, 7)) (.next ([-667125000000], [765000000000])
    (some (0, 7, 7)) (some (0, 7, 7)) (.next ([-1971000000000], [2250000000000]) (some (0, 7, 7))
    (some (0, 7, 7)) (.next ([-1303875000000], [1485000000000]) (some (0, 7, 7)) (some (0, 7, 7))
    (.next ([-2805000000000], [3193875000000]) (some (0, 7, 7)) (some (0, 7, 7)) (.next
    ([-5625000000000], [6270000000000]) (some (0, 7, 7)) (some (0, 7, 7)) (.next ([-4321125000000],
    [4785000000000]) (some (0, 7, 6)) (some (0, 7, 6)) (.next ([-3654000000000], [4020000000000])
    (some (0, 7, 6)) (some (0, 7, 6)) (.terminal (some (0, 7, 6)) (some (0, 7, 6)) (some (0, 7,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan28Owner4Part1 : FanWitness := (.next ([3375000000000], [915000000000]) (some (6, 1, 7)) (some
    (6, 1, 7)) (.next ([4678875000000], [1920000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([6270000000000], [2730000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([1650000000000],
    [915000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([3375000000000], [2565000000000])
    (some (6, 1, 7)) (some (6, 1, 7)) (.next ([3375000000000], [3405000000000]) (some (6, 1, 7))
    (some (6, 1, 7)) (.next ([531000000000], [594000000000]) (some (6, 1, 7)) (some (6, 1, 7))
    (.next ([2250000000000], [3096000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([1980000000000], [2730000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([1056000000000],
    [2040000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([628875000000], [1261125000000])
    (some (6, 1, 7)) (some (6, 1, 7)) (.next ([2865000000000], [6135000000000]) (some (6, 1, 7))
    (some (6, 1, 7)) (.next ([1485000000000], [3193875000000]) (some (6, 1, 7)) (some (6, 1, 7))
    (.next ([810000000000], [2565000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([885000000000], [3405000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([97875000000],
    [667125000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([279000000000], [1971000000000]) (some
    (6, 1, 7)) (some (6, 1, 7)) (.next ([181125000000], [1303875000000]) (some (6, 1, 7)) (some (6,
    1, 7)) (.next ([388875000000], [2805000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([645000000000], [5625000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([463875000000],
    [4321125000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([366000000000], [3654000000000])
    (some (6, 1, 7)) (some (6, 1, 7)) (.next ([0], [3405000000000]) (some (6, 1, 7)) (some (6, 1,
    7)) (.next ([-30000000000], [5970000000000]) (some (0, 1, 7)) (some (0, 1, 7))
    fan28Owner4Part0))))))))))))))))))))))))

end Sext330000340000
end ConwaySoifer.Simplified.Certificates
