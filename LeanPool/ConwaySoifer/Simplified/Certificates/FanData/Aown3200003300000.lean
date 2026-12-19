/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Certificates.Witness

/-! Exact fan data for Aown3200003300000. -/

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
namespace Aown320000330000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan5Owner0Part0 : FanWitness := (.next ([6510000000000], [3555000000000]) (some (5, 1, 6)) (some
    (5, 1, 6)) (.next ([796800000000, -2010000000000], [596400000000, 4020000000000]) (some (5, 1,
    6)) (some (5, 1, 6)) (.next ([5116800000000, -2010000000000], [4151400000000, 4020000000000])
    (some (5, 1, 6)) (some (5, 1, 6)) (.next ([1393200000000, 2010000000000], [1333200000000,
    2010000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([690000000000], [690000000000]) (some
    (5, 1, 6)) (some (5, 1, 6)) (.next ([1333200000000, 2010000000000], [1393200000000,
    2010000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([690000000000], [750000000000]) (some
    (5, 1, 6)) (some (5, 1, 6)) (.next ([596400000000, 4020000000000], [796800000000,
    -2010000000000]) (some (0, 1, 6)) (some (0, 1, 6)) (.next ([46800000000, -2010000000000],
    [2036400000000, 4020000000000]) (some (0, 1, 6)) (some (0, 2, 6)) (.next ([0], [2130000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-46800000000, 2010000000000], [2083200000000,
    2010000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-106800000000, 2010000000000],
    [2083200000000, 2010000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1425000000000],
    [7935000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-2175000000000], [9375000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-2221800000000, 2010000000000], [7338600000000,
    -4020000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-3555000000000], [10065000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-596400000000, -4020000000000], [1393200000000,
    2010000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-4151400000000, -4020000000000],
    [9268200000000, 2010000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1333200000000,
    -2010000000000], [2726400000000, 4020000000000]) (some (0, 2, 6)) (some (0, 6, 6)) (.next
    ([-690000000000], [1380000000000]) (some (0, 6, 6)) (some (0, 6, 6)) (.next ([-1393200000000,
    -2010000000000], [2726400000000, 4020000000000]) (some (0, 6, 6)) (some (1, 6, 6)) (.next
    ([-750000000000], [1440000000000]) (some (1, 6, 6)) (some (1, 6, 6)) (.next ([-796800000000,
    2010000000000], [1393200000000, 2010000000000]) (some (1, 6, 6)) (some (1, 6, 6)) (.next
    ([-2036400000000, -4020000000000], [2083200000000, 2010000000000]) (some (1, 6, 6)) (some (1, 6,
    6)) (.terminal (some (1, 6, 6)) (some (1, 6, 6)) (some (1, 6, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan6Owner0Part0 : FanWitness := (.next ([4680000000000], [4695000000000]) (some (5, 1, 6)) (some
    (5, 1, 6)) (.next ([1333200000000, 2010000000000], [1393200000000, 2010000000000]) (some (5, 1,
    6)) (some (5, 1, 6)) (.next ([690000000000], [750000000000]) (some (5, 1, 6)) (some (5, 1, 6))
    (.next ([596400000000, 4020000000000], [796800000000, -2010000000000]) (some (0, 1, 6)) (some
    (0, 1, 6)) (.next ([3930000000000], [6135000000000]) (some (0, 1, 6)) (some (0, 2, 6)) (.next
    ([2596800000000, -2010000000000], [4741800000000, -2010000000000]) (some (0, 2, 6)) (some (0, 2,
    6)) (.next ([2550000000000], [6825000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next
    ([1953600000000, -4020000000000], [6028200000000, 2010000000000]) (some (0, 2, 6)) (some (0, 2,
    6)) (.next ([46800000000, -2010000000000], [2036400000000, 4020000000000]) (some (0, 2, 6))
    (some (0, 6, 6)) (.next ([0], [2130000000000]) (some (0, 6, 6)) (some (0, 6, 6)) (.next
    ([-46800000000, 2010000000000], [2083200000000, 2010000000000]) (some (0, 6, 6)) (some (0, 6,
    6)) (.next ([-106800000000, 2010000000000], [2083200000000, 2010000000000]) (some (0, 6, 6))
    (some (0, 6, 6)) (.next ([-596400000000, -4020000000000], [1393200000000, 2010000000000]) (some
    (0, 6, 6)) (some (0, 6, 6)) (.next ([-1333200000000, -2010000000000], [2726400000000,
    4020000000000]) (some (0, 6, 6)) (some (0, 6, 6)) (.next ([-690000000000], [1380000000000])
    (some (0, 6, 6)) (some (0, 6, 6)) (.next ([-4695000000000], [9375000000000]) (some (0, 6, 6))
    (some (1, 6, 6)) (.next ([-1393200000000, -2010000000000], [2726400000000, 4020000000000]) (some
    (1, 6, 5)) (some (1, 6, 5)) (.next ([-750000000000], [1440000000000]) (some (1, 6, 5)) (some (1,
    6, 5)) (.next ([-796800000000, 2010000000000], [1393200000000, 2010000000000]) (some (1, 6, 5))
    (some (1, 6, 5)) (.next ([-6135000000000], [10065000000000]) (some (1, 6, 5)) (some (1, 6, 5))
    (.next ([-4741800000000, 2010000000000], [7338600000000, -4020000000000]) (some (1, 6, 5)) (some
    (1, 6, 5)) (.next ([-6825000000000], [9375000000000]) (some (1, 6, 5)) (some (1, 6, 5)) (.next
    ([-6028200000000, -2010000000000], [7981800000000, -2010000000000]) (some (1, 6, 5)) (some (1,
    6, 5)) (.next ([-2036400000000, -4020000000000], [2083200000000, 2010000000000]) (some (1, 6,
    5)) (some (1, 6, 5)) (.terminal (some (1, 6, 5)) (some (1, 6, 5)) (some (1, 6,
    5)))))))))))))))))))))))))))

end Aown320000330000
end ConwaySoifer.Simplified.Certificates
