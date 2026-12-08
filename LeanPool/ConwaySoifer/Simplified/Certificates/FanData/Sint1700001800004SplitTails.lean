/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint170000180000

/-! Shared fan tails used by the separate split interval checks. -/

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
def fan32Owner6Part0 : FanWitness := (.next ([1350000000000, -9000000000000], [2025000000000,
    9000000000000]) (some (6, 2, 6)) (some (6, 2, 6)) (.next ([1335000000000, -9000000000000],
    [2040000000000, 9000000000000]) (some (6, 2, 6)) (some (6, 2, 6)) (.next ([2865000000000],
    [4635000000000]) (some (6, 2, 6)) (some (6, 2, 6)) (.next ([1035000000000, 9000000000000],
    [1845000000000, -9000000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([1020000000000,
    9000000000000], [1845000000000, -9000000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
    ([1125000000000], [2040000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([2655000000000],
    [6375000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([1020000000000, 9000000000000],
    [7500000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([0], [15000000000]) (some (5, 2, 6))
    (some (5, 2, 6)) (.next ([-510000000000], [7500000000000]) (some (0, 2, 6)) (some (0, 3, 6))
    (.next ([-510000000000], [5970000000000, -9000000000000]) (some (0, 3, 6)) (some (0, 3, 6))
    (.next ([-405000000000, -9000000000000], [3570000000000, 9000000000000]) (some (0, 3, 6)) (some
    (0, 3, 6)) (.next ([-495000000000], [3375000000000]) (some (0, 3, 6)) (some (1, 3, 6)) (.next
    ([-510000000000], [3375000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next ([-510000000000,
    9000000000000], [1635000000000, -9000000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-1530000000000, -9000000000000], [3060000000000, 18000000000000]) (some (1, 3, 6)) (some (1,
    3, 6)) (.next ([-2025000000000, -9000000000000], [3375000000000]) (some (1, 3, 6)) (some (1, 3,
    6)) (.next ([-2040000000000, -9000000000000], [3375000000000]) (some (1, 3, 6)) (some (1, 3, 6))
    (.next ([-4635000000000], [7500000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-1845000000000, 9000000000000], [2880000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-1845000000000, 9000000000000], [2865000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-2040000000000], [3165000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next ([-6375000000000],
    [9030000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next ([-7500000000000, 0], [8520000000000,
    9000000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.terminal (some (1, 3, 6)) (some (1, 3, 6))
    (some (1, 3, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan32Owner6Part1 : FanWitness := (.next ([2880000000000], [495000000000]) (some (6, 1, 6)) (some
    (6, 1, 6)) (.next ([2865000000000], [510000000000]) (some (6, 1, 6)) (some (6, 1, 6)) (.next
    ([1125000000000, 0], [510000000000, -9000000000000]) (some (6, 1, 6)) (some (6, 1, 6)) (.next
    ([1530000000000, 9000000000000], [1530000000000, 9000000000000]) (some (6, 1, 6)) (some (6, 2,
    6)) (.next ([1035000000000, 9000000000000], [1845000000000, -9000000000000]) (some (6, 2, 6))
    (some (6, 2, 6)) (.next ([1020000000000, 9000000000000], [1845000000000, -9000000000000]) (some
    (6, 2, 6)) (some (5, 2, 6)) (.next ([1125000000000], [2040000000000]) (some (5, 2, 6)) (some (5,
    2, 6)) (.next ([2655000000000], [6375000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
    ([1020000000000, 9000000000000], [7500000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([0],
    [15000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([-510000000000], [7500000000000]) (some
    (0, 2, 6)) (some (0, 3, 6)) (.next ([-510000000000], [5970000000000, -9000000000000]) (some (0,
    3, 6)) (some (0, 3, 6)) (.next ([-210000000000], [1755000000000]) (some (0, 3, 6)) (some (0, 3,
    6)) (.next ([-210000000000], [1740000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next
    ([-405000000000, -9000000000000], [3570000000000, 9000000000000]) (some (0, 3, 6)) (some (1, 3,
    6)) (.next ([-495000000000], [3375000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-510000000000], [3375000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next ([-510000000000,
    9000000000000], [1635000000000, -9000000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-1530000000000, -9000000000000], [3060000000000, 18000000000000]) (some (1, 3, 6)) (some (1,
    3, 6)) (.next ([-1845000000000, 9000000000000], [2880000000000]) (some (1, 3, 6)) (some (1, 3,
    6)) (.next ([-1845000000000, 9000000000000], [2865000000000]) (some (1, 3, 6)) (some (1, 3, 6))
    (.next ([-2040000000000], [3165000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-6375000000000], [9030000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next ([-7500000000000,
    0], [8520000000000, 9000000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.terminal (some (1, 3,
    6)) (some (1, 3, 6)) (some (1, 3, 6)))))))))))))))))))))))))))

end Sint170000180000
end ConwaySoifer.Simplified.Certificates
