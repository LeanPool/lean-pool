/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext300000310000

/-! Shared orientation-fan witness data for `Sext3000003100001`. -/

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
namespace Sext300000310000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan8Owner0Part0 : FanWitness := (.next ([0], [150000000000]) (some (6, 7, 3)) (some (6, 7, 4))
    (.next ([-129000000000, 2070000000000], [1971000000000, 2070000000000]) (some (0, 7, 4)) (some
    (0, 7, 4)) (.next ([-450000000000], [6750000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-150000000000], [2100000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-825000000000],
    [6750000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-975000000000], [6750000000000])
    (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-1650000000000], [7350000000000]) (some (0, 7, 4))
    (some (0, 7, 4)) (.next ([-1800000000000], [7350000000000]) (some (0, 7, 4)) (some (0, 7, 4))
    (.next ([-225000000000], [825000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-2292000000000, -4140000000000], [6621000000000, 2070000000000]) (some (0, 7, 4)) (some (0, 7,
    4)) (.next ([-4260000000000], [9735000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-600000000000], [1200000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-729000000000,
    2070000000000], [1371000000000, 2070000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-5610000000000], [10335000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-750000000000],
    [1350000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-729000000000, 2070000000000],
    [1221000000000, 2070000000000]) (some (0, 7, 4)) (some (0, 7, 5)) (.next ([-6210000000000],
    [9735000000000]) (some (0, 7, 5)) (some (1, 7, 5)) (.next ([-6210000000000], [9585000000000])
    (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-5481000000000, -2070000000000], [8364000000000,
    -2070000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-4035000000000], [5175000000000])
    (some (1, 7, 5)) (some (7, 7, 5)) (.next ([-4800000000000], [5925000000000]) (some (7, 3, 5))
    (some (7, 3, 5)) (.next ([-3810000000000], [4350000000000]) (some (7, 3, 5)) (some (7, 3, 5))
    (.next ([-6150000000000], [6525000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next
    ([-5400000000000], [5700000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.terminal (some (7, 3,
    5)) (some (7, 3, 5)) (some (7, 3, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part0 : FanWitness := (.next ([0], [150000000000]) (some (6, 7, 3)) (some (6, 7, 4))
    (.next ([-129000000000, 2070000000000], [1971000000000, 2070000000000]) (some (0, 7, 4)) (some
    (0, 7, 4)) (.next ([-450000000000], [6750000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-150000000000], [2100000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-825000000000],
    [6750000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-975000000000], [6750000000000])
    (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-1650000000000], [7350000000000]) (some (0, 7, 4))
    (some (0, 7, 4)) (.next ([-1800000000000], [7350000000000]) (some (0, 7, 4)) (some (0, 7, 4))
    (.next ([-225000000000], [825000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-2292000000000, -4140000000000], [6621000000000, 2070000000000]) (some (0, 7, 4)) (some (0, 7,
    4)) (.next ([-4275000000000], [9750000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-600000000000], [1200000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-729000000000,
    2070000000000], [1371000000000, 2070000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
    ([-5625000000000], [10350000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-750000000000],
    [1350000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([-729000000000, 2070000000000],
    [1221000000000, 2070000000000]) (some (0, 7, 4)) (some (0, 7, 5)) (.next ([-6225000000000],
    [9750000000000]) (some (0, 7, 5)) (some (1, 7, 5)) (.next ([-6225000000000], [9600000000000])
    (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-5496000000000, -2070000000000], [8379000000000,
    -2070000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-4050000000000], [5175000000000])
    (some (1, 7, 5)) (some (7, 7, 5)) (.next ([-4800000000000], [5925000000000]) (some (7, 3, 5))
    (some (7, 3, 5)) (.next ([-3825000000000], [4350000000000]) (some (7, 3, 5)) (some (7, 3, 5))
    (.next ([-6150000000000], [6525000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next
    ([-5400000000000], [5700000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.terminal (some (7, 3,
    5)) (some (7, 3, 5)) (some (7, 3, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan14Owner0Part0 : FanWitness := (.next ([0], [150000000000]) (some (7, 2, 3)) (some (7, 2, 4))
    (.next ([-129000000000, 2070000000000], [1971000000000, 2070000000000]) (some (7, 2, 4)) (some
    (7, 2, 4)) (.next ([-450000000000], [6750000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
    ([-150000000000], [2100000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([-825000000000],
    [6750000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([-750000000000], [5400000000000])
    (some (7, 2, 4)) (some (7, 2, 4)) (.next ([-975000000000], [6750000000000]) (some (7, 2, 4))
    (some (7, 2, 4)) (.next ([-600000000000], [3300000000000]) (some (7, 2, 4)) (some (7, 2, 4))
    (.next ([-750000000000], [3450000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
    ([-1650000000000], [7350000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([-1800000000000],
    [7350000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([-225000000000], [825000000000])
    (some (7, 2, 4)) (some (7, 2, 4)) (.next ([-1350000000000], [4650000000000]) (some (7, 2, 4))
    (some (7, 3, 4)) (.next ([-2292000000000, -4140000000000], [6621000000000, 2070000000000]) (some
    (7, 3, 4)) (some (7, 3, 4)) (.next ([-4275000000000], [9450000000000]) (some (7, 3, 4)) (some
    (7, 3, 4)) (.next ([-600000000000], [1200000000000]) (some (7, 3, 4)) (some (7, 3, 4)) (.next
    ([-5100000000000], [10050000000000]) (some (7, 3, 4)) (some (7, 3, 4)) (.next ([-729000000000,
    2070000000000], [1371000000000, 2070000000000]) (some (7, 3, 4)) (some (7, 3, 4)) (.next
    ([-750000000000], [1350000000000]) (some (7, 3, 4)) (some (7, 3, 4)) (.next ([-729000000000,
    2070000000000], [1221000000000, 2070000000000]) (some (7, 3, 4)) (some (7, 3, 5)) (.next
    ([-4800000000000], [5925000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-2808000000000,
    4140000000000], [3429000000000, -2070000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next
    ([-6150000000000], [6525000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-5400000000000],
    [5700000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.terminal (some (7, 3, 5)) (some (7, 3, 5))
    (some (7, 3, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan15Owner0Part0 : FanWitness := (.next ([0], [150000000000]) (some (7, 2, 7)) (some (7, 2, 7))
    (.next ([-129000000000, 2070000000000], [1971000000000, 2070000000000]) (some (7, 2, 7)) (some
    (7, 2, 7)) (.next ([-450000000000], [6750000000000]) (some (7, 2, 7)) (some (7, 2, 7)) (.next
    ([-150000000000], [2100000000000]) (some (7, 2, 7)) (some (7, 2, 7)) (.next ([-450000000000],
    [3825000000000]) (some (7, 2, 7)) (some (7, 2, 7)) (.next ([-825000000000], [6750000000000])
    (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-450000000000], [3675000000000]) (some (0, 2, 7))
    (some (0, 2, 7)) (.next ([-975000000000], [6750000000000]) (some (0, 2, 7)) (some (0, 2, 7))
    (.next ([-1650000000000], [7350000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
    ([-1179000000000, 2070000000000], [5046000000000, 2070000000000]) (some (0, 2, 7)) (some (0, 2,
    7)) (.next ([-1800000000000], [7350000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
    ([-225000000000], [825000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-1050000000000],
    [3075000000000]) (some (0, 2, 7)) (some (0, 3, 7)) (.next ([-2292000000000, -4140000000000],
    [6621000000000, 2070000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-600000000000],
    [1200000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-729000000000, 2070000000000],
    [1371000000000, 2070000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-750000000000],
    [1350000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-729000000000, 2070000000000],
    [1221000000000, 2070000000000]) (some (0, 3, 7)) (some (0, 3, 7)) (.next ([-2400000000000],
    [3675000000000]) (some (0, 3, 7)) (some (1, 3, 7)) (.next ([-7200000000000], [9600000000000])
    (some (1, 3, 7)) (some (1, 3, 7)) (.next ([-4800000000000], [5925000000000]) (some (1, 3, 7))
    (some (1, 3, 7)) (.next ([-7800000000000], [9375000000000]) (some (1, 3, 7)) (some (1, 3, 7))
    (.next ([-6150000000000], [6525000000000]) (some (1, 3, 7)) (some (1, 3, 7)) (.next
    ([-5400000000000], [5700000000000]) (some (1, 3, 7)) (some (1, 3, 7)) (.terminal (some (1, 3,
    7)) (some (1, 3, 7)) (some (1, 3, 7)))))))))))))))))))))))))))

end Sext300000310000
end ConwaySoifer.Simplified.Certificates
