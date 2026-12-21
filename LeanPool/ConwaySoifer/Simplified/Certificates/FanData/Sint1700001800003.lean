/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Certificates.Witness

/-! Exact fan data for Sint1700001800003. -/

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
namespace Sint170000180000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan27Owner0Part0 : FanWitness := (.next ([2040000000000], [5325000000000]) (some (6, 3, 5))
    (some (6, 3, 5)) (.next ([1275000000000], [5730000000000]) (some (6, 3, 5)) (some (6, 3, 5))
    (.next ([885000000000], [6495000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next
    ([870000000000], [7995000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([135000000000],
    [1260000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([0], [1275000000000]) (some (6, 3,
    5)) (some (6, 3, 5)) (.next ([-225000000000], [4560000000000]) (some (6, 3, 5)) (some (6, 3, 5))
    (.next ([-510000000000], [6630000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next
    ([-615000000000], [7980000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-990000000000],
    [8865000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-615000000000], [5325000000000])
    (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-990000000000], [7590000000000]) (some (6, 3, 5))
    (some (6, 3, 5)) (.next ([-1875000000000], [9375000000000]) (some (6, 3, 5)) (some (6, 3, 5))
    (.next ([-1500000000000], [5835000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next
    ([-2010000000000], [5460000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-375000000000],
    [885000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-1170000000000], [2670000000000])
    (some (6, 3, 5)) (some (6, 4, 5)) (.next ([-885000000000], [1785000000000]) (some (6, 4, 5))
    (some (6, 4, 5)) (.next ([-390000000000], [765000000000]) (some (6, 4, 5)) (some (6, 4, 5))
    (.next ([-5325000000000], [7365000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next
    ([-5730000000000], [7005000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-6495000000000],
    [7380000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-7995000000000], [8865000000000])
    (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-1260000000000], [1395000000000]) (some (6, 4, 5))
    (some (6, 4, 6)) (.terminal (some (6, 4, 6)) (some (6, 4, 6)) (some (6, 4,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan27Owner4Part0 : FanWitness := (.next ([5121000000000, 0], [1530000000000, 9000000000000])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([3060000000000, -9000000000000], [1971000000000,
    9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2880000000000], [2250000000000])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2370000000000], [2370000000000]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([2469000000000], [4080000000000]) (some (5, 1, 2)) (some (5, 1, 2))
    (.next ([1350000000000, -9000000000000], [3780000000000, 9000000000000]) (some (5, 1, 2)) (some
    (5, 1, 5)) (.next ([510000000000], [1869000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next
    ([510000000000], [6990000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([99000000000],
    [1710000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([90000000000], [4590000000000]) (some
    (4, 1, 5)) (some (4, 1, 5)) (.next ([0, 0], [1530000000000, 9000000000000]) (some (4, 1, 5))
    (some (4, 1, 5)) (.next ([-9000000000], [2880000000000]) (some (0, 1, 5)) (some (0, 1, 5))
    (.next ([-441000000000], [5031000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-1020000000000, -9000000000000], [8520000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 1,
    5)) (.next ([-1530000000000, -9000000000000], [6651000000000, 9000000000000]) (some (0, 1, 5))
    (some (0, 1, 5)) (.next ([-1971000000000, -9000000000000], [5031000000000, 0]) (some (0, 1, 5))
    (some (0, 1, 5)) (.next ([-2250000000000], [5130000000000]) (some (0, 1, 5)) (some (0, 2, 5))
    (.next ([-2370000000000], [4740000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-4080000000000], [6549000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-3780000000000,
    -9000000000000], [5130000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1869000000000],
    [2379000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-6990000000000], [7500000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1710000000000], [1809000000000]) (some (0, 2, 5))
    (some (0, 2, 5)) (.next ([-4590000000000], [4680000000000]) (some (0, 2, 5)) (some (0, 2, 5))
    (.terminal (some (0, 2, 5)) (some (0, 2, 5)) (some (0, 2, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan29Owner0Part0 : FanWitness := (.next ([1020000000000], [3990000000000]) (some (6, 3, 5))
    (some (6, 3, 5)) (.next ([1275000000000], [5730000000000]) (some (6, 3, 5)) (some (6, 3, 5))
    (.next ([885000000000], [6495000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next
    ([135000000000], [1260000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([120000000000],
    [3105000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([0], [1275000000000]) (some (6, 3,
    5)) (some (6, 3, 5)) (.next ([-225000000000], [4560000000000]) (some (6, 3, 5)) (some (6, 3, 5))
    (.next ([-510000000000], [6630000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next
    ([-615000000000], [5325000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-1500000000000],
    [5835000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-2010000000000], [5460000000000])
    (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-375000000000], [885000000000]) (some (6, 3, 5))
    (some (6, 3, 5)) (.next ([-1170000000000], [2670000000000]) (some (6, 3, 5)) (some (6, 4, 5))
    (.next ([-885000000000], [1785000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next
    ([-390000000000], [765000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-5610000000000],
    [10110000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-4440000000000], [7440000000000])
    (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-3105000000000], [4500000000000]) (some (6, 4, 5))
    (some (6, 4, 5)) (.next ([-2730000000000], [3615000000000]) (some (6, 4, 5)) (some (6, 4, 5))
    (.next ([-3990000000000], [5010000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next
    ([-5730000000000], [7005000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-6495000000000],
    [7380000000000]) (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-1260000000000], [1395000000000])
    (some (6, 4, 5)) (some (6, 4, 5)) (.next ([-3105000000000], [3225000000000]) (some (6, 4, 5))
    (some (6, 4, 5)) (.terminal (some (6, 4, 5)) (some (6, 4, 5)) (some (6, 4,
    5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan30Owner6Part0 : FanWitness := (.next ([5010000000000], [4500000000000]) (some (6, 2, 4))
    (some (6, 2, 4)) (.next ([1530000000000, 9000000000000], [1530000000000, 9000000000000]) (some
    (6, 2, 4)) (some (6, 2, 4)) (.next ([1350000000000, -9000000000000], [2025000000000,
    9000000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([1335000000000, -9000000000000],
    [2040000000000, 9000000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([3480000000000,
    -9000000000000], [6030000000000, 9000000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next
    ([1125000000000], [2040000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([2145000000000],
    [3990000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([2130000000000], [4005000000000])
    (some (6, 2, 4)) (some (6, 2, 4)) (.next ([0], [15000000000]) (some (6, 2, 4)) (some (6, 2, 4))
    (.next ([-210000000000], [1755000000000]) (some (6, 2, 4)) (some (6, 3, 4)) (.next
    ([-210000000000], [1740000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-495000000000],
    [3375000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-510000000000], [3375000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-510000000000, 9000000000000], [1635000000000,
    -9000000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2970000000000, 9000000000000],
    [7980000000000, -9000000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2460000000000],
    [6345000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-4500000000000], [9510000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-1530000000000, -9000000000000], [3060000000000,
    18000000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2025000000000, -9000000000000],
    [3375000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2040000000000, -9000000000000],
    [3375000000000]) (some (6, 3, 4)) (some (6, 3, 5)) (.next ([-6030000000000, -9000000000000],
    [9510000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-2040000000000], [3165000000000])
    (some (6, 3, 5)) (some (6, 3, 5)) (.next ([-3990000000000], [6135000000000]) (some (6, 3, 5))
    (some (6, 3, 5)) (.next ([-4005000000000], [6135000000000]) (some (6, 3, 5)) (some (6, 3, 5))
    (.terminal (some (6, 3, 5)) (some (6, 3, 6)) (some (6, 3, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan31Owner6Part0 : FanWitness := (.next ([1530000000000], [210000000000]) (some (5, 6, 4)) (some
    (5, 6, 4)) (.next ([2880000000000], [495000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next
    ([2865000000000], [510000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([1125000000000, 0],
    [510000000000, -9000000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([4710000000000],
    [2535000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([1530000000000, 9000000000000],
    [1530000000000, 9000000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([1350000000000,
    -9000000000000], [2025000000000, 9000000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next
    ([1335000000000, -9000000000000], [2040000000000, 9000000000000]) (some (5, 6, 4)) (some (5, 6,
    4)) (.next ([1125000000000], [2040000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next
    ([630000000000], [6120000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([630000000000],
    [7650000000000, 9000000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([0], [15000000000])
    (some (5, 6, 4)) (some (5, 6, 4)) (.next ([-210000000000], [1755000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-210000000000], [1740000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-495000000000], [3375000000000]) (some (0, 6, 4)) (some (1, 6, 4)) (.next
    ([-510000000000], [3375000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-510000000000,
    9000000000000], [1635000000000, -9000000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next
    ([-2535000000000], [7245000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-1530000000000,
    -9000000000000], [3060000000000, 18000000000000]) (some (1, 6, 4)) (some (6, 6, 4)) (.next
    ([-2025000000000, -9000000000000], [3375000000000]) (some (6, 6, 4)) (some (6, 6, 4)) (.next
    ([-2040000000000, -9000000000000], [3375000000000]) (some (6, 6, 4)) (some (6, 6, 5)) (.next
    ([-2040000000000], [3165000000000]) (some (6, 6, 5)) (some (6, 6, 5)) (.next ([-6120000000000],
    [6750000000000]) (some (6, 6, 5)) (some (6, 6, 5)) (.next ([-7650000000000, -9000000000000],
    [8280000000000, 9000000000000]) (some (6, 3, 5)) (some (6, 3, 5)) (.terminal (some (6, 3, 5))
    (some (6, 3, 5)) (some (6, 3, 5)))))))))))))))))))))))))))

end Sint170000180000
end ConwaySoifer.Simplified.Certificates
