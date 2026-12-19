/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Certificates.Witness

/-! Exact fan data for Sext1500001600002. -/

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
namespace Sext150000160000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan17Owner3Part0 : FanWitness := (.next ([1680000000000], [750000000000]) (some (4, 5, 2)) (some
    (4, 5, 2)) (.next ([1650000000000, -9000000000000], [780000000000, 9000000000000]) (some (4, 5,
    2)) (some (4, 5, 2)) (.next ([4425000000000], [2895000000000]) (some (4, 5, 2)) (some (4, 5, 3))
    (.next ([1350000000000, 9000000000000], [1350000000000, 9000000000000]) (some (4, 5, 3)) (some
    (4, 5, 3)) (.next ([5025000000000, 9000000000000], [5325000000000]) (some (4, 5, 3)) (some (4,
    5, 3)) (.next ([3675000000000], [3975000000000, -9000000000000]) (some (4, 5, 3)) (some (4, 5,
    3)) (.next ([3675000000000], [5325000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next
    ([570000000000], [1110000000000]) (some (4, 5, 3)) (some (5, 5, 3)) (.next ([330000000000,
    -9000000000000], [750000000000]) (some (5, 5, 3)) (some (5, 5, 3)) (.next ([600000000000,
    9000000000000], [2430000000000]) (some (5, 5, 3)) (some (5, 5, 3)) (.next ([570000000000],
    [2430000000000]) (some (5, 5, 3)) (some (5, 5, 3)) (.next ([0], [1350000000000, 9000000000000])
    (some (5, 5, 3)) (some (5, 5, 3)) (.next ([-2325000000000], [8430000000000]) (some (5, 5, 3))
    (some (5, 5, 3)) (.next ([-750000000000], [2430000000000]) (some (5, 2, 3)) (some (5, 2, 3))
    (.next ([-780000000000, -9000000000000], [2430000000000]) (some (5, 2, 3)) (some (5, 2, 3))
    (.next ([-2895000000000], [7320000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
    ([-1350000000000, -9000000000000], [2700000000000, 18000000000000]) (some (5, 2, 3)) (some (5,
    2, 3)) (.next ([-5325000000000, 0], [10350000000000, 9000000000000]) (some (5, 2, 3)) (some (5,
    2, 3)) (.next ([-3975000000000, 9000000000000], [7650000000000, -9000000000000]) (some (5, 2,
    3)) (some (5, 2, 3)) (.next ([-5325000000000], [9000000000000]) (some (5, 2, 3)) (some (5, 2,
    3)) (.next ([-1110000000000], [1680000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
    ([-750000000000], [1080000000000, -9000000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
    ([-2430000000000, 0], [3030000000000, 9000000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.next
    ([-2430000000000], [3000000000000]) (some (5, 2, 3)) (some (5, 2, 3)) (.terminal (some (5, 2,
    3)) (some (5, 2, 3)) (some (5, 2, 3)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan21Owner3Part0 : FanWitness := (.next ([900000000000], [1500000000000]) (some (5, 6, 6)) (some
    (5, 6, 6)) (.next ([900000000000], [1950000000000]) (some (5, 6, 6)) (some (5, 6, 6)) (.next
    ([1125000000000], [3375000000000]) (some (5, 6, 6)) (some (5, 6, 6)) (.next ([1725000000000,
    9000000000000], [6825000000000, -9000000000000]) (some (5, 6, 6)) (some (5, 6, 6)) (.next
    ([675000000000], [3825000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([375000000000,
    9000000000000], [3600000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([375000000000],
    [8175000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([0], [1350000000000, 9000000000000])
    (some (5, 6, 4)) (some (5, 6, 4)) (.next ([-300000000000], [4350000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-975000000000, -9000000000000], [8175000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-750000000000], [4800000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-675000000000, -9000000000000], [3825000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-975000000000], [3600000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-2250000000000], [7200000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2025000000000,
    9000000000000], [4500000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-1350000000000,
    -9000000000000], [2700000000000, 18000000000000]) (some (0, 6, 4)) (some (1, 6, 4)) (.next
    ([-2475000000000, 9000000000000], [4500000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next
    ([-1500000000000], [2400000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-1950000000000],
    [2850000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-3375000000000], [4500000000000])
    (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-6825000000000, 9000000000000], [8550000000000])
    (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-3825000000000], [4500000000000]) (some (1, 6, 4))
    (some (1, 6, 4)) (.next ([-3600000000000, 0], [3975000000000, 9000000000000]) (some (1, 6, 4))
    (some (1, 6, 4)) (.next ([-8175000000000], [8550000000000]) (some (1, 6, 4)) (some (1, 6, 4))
    (.terminal (some (1, 6, 4)) (some (1, 6, 4)) (some (1, 6, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan21Owner4Part0 : FanWitness := (.next ([1920000000000, 9000000000000], [1080000000000,
    -9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([450000000000], [375000000000]) (some
    (4, 1, 5)) (some (4, 1, 5)) (.next ([2430000000000], [2325000000000]) (some (4, 1, 5)) (some (4,
    1, 5)) (.next ([1980000000000], [1950000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next
    ([3225000000000], [4950000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([2850000000000],
    [5775000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1350000000000, 9000000000000],
    [5325000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([570000000000], [2430000000000])
    (some (4, 1, 5)) (some (4, 1, 5)) (.next ([900000000000, 9000000000000], [4950000000000]) (some
    (4, 1, 5)) (some (4, 1, 5)) (.next ([900000000000, 9000000000000], [7275000000000,
    -9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([0], [5325000000000]) (some (4, 1,
    5)) (some (4, 1, 5)) (.next ([-450000000000], [8625000000000]) (some (0, 1, 5)) (some (0, 1, 5))
    (.next ([-450000000000], [4950000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-1020000000000], [6195000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-1080000000000,
    9000000000000], [3000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-375000000000],
    [825000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-2325000000000], [4755000000000])
    (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-1950000000000], [3930000000000]) (some (0, 1, 5))
    (some (0, 1, 5)) (.next ([-4950000000000], [8175000000000]) (some (0, 1, 5)) (some (0, 1, 5))
    (.next ([-5775000000000], [8625000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-5325000000000], [6675000000000, 9000000000000]) (some (0, 1, 5)) (some (0, 5, 5)) (.next
    ([-2430000000000], [3000000000000]) (some (0, 5, 5)) (some (0, 5, 5)) (.next ([-4950000000000],
    [5850000000000, 9000000000000]) (some (0, 5, 5)) (some (0, 5, 5)) (.next ([-7275000000000,
    9000000000000], [8175000000000]) (some (0, 5, 5)) (some (0, 5, 5)) (.terminal (some (0, 5, 4))
    (some (0, 5, 4)) (some (0, 5, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan22Owner3Part0 : FanWitness := (.next ([2475000000000, 9000000000000], [2025000000000,
    -9000000000000]) (some (6, 6, 3)) (some (6, 6, 3)) (.next ([1350000000000, 9000000000000],
    [1350000000000, 9000000000000]) (some (6, 6, 3)) (some (6, 6, 3)) (.next ([4500000000000],
    [5100000000000]) (some (6, 1, 3)) (some (6, 1, 3)) (.next ([4500000000000], [5550000000000])
    (some (6, 1, 3)) (some (6, 1, 4)) (.next ([900000000000], [1500000000000]) (some (6, 1, 4))
    (some (6, 1, 4)) (.next ([900000000000], [1950000000000]) (some (6, 1, 4)) (some (6, 2, 4))
    (.next ([1125000000000], [3375000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next
    ([1350000000000, 9000000000000], [4875000000000, -9000000000000]) (some (6, 2, 4)) (some (6, 2,
    4)) (.next ([675000000000], [3825000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next
    ([375000000000, 9000000000000], [3600000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([0],
    [1350000000000, 9000000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([-225000000000,
    -9000000000000], [3375000000000]) (some (6, 2, 4)) (some (6, 3, 4)) (.next ([-675000000000,
    -9000000000000], [3825000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-975000000000],
    [3600000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2025000000000, 9000000000000],
    [4500000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-1350000000000, -9000000000000],
    [2700000000000, 18000000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-5100000000000],
    [9600000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-5550000000000], [10050000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-1500000000000], [2400000000000]) (some (6, 3, 4))
    (some (6, 3, 4)) (.next ([-1950000000000], [2850000000000]) (some (6, 3, 4)) (some (6, 3, 4))
    (.next ([-3375000000000], [4500000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next
    ([-4875000000000, 9000000000000], [6225000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next
    ([-3825000000000], [4500000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-3600000000000,
    0], [3975000000000, 9000000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.terminal (some (6, 3,
    4)) (some (6, 3, 4)) (some (6, 3, 4)))))))))))))))))))))))))))

end Sext150000160000
end ConwaySoifer.Simplified.Certificates
