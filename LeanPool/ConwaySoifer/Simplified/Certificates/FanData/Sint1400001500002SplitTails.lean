/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint140000150000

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
namespace Sint140000150000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan18Owner4Part0 : FanWitness := (.next ([7590000000000, 9000000000000], [990000000000,
    -9000000000000]) (some (3, 1, 5)) (some (3, 1, 5)) (.next ([2625000000000], [840000000000])
    (some (3, 1, 5)) (some (3, 1, 5)) (.next ([6330000000000], [2250000000000]) (some (3, 1, 5))
    (some (3, 1, 5)) (.next ([5070000000000, -9000000000000], [2250000000000, 0]) (some (3, 1, 5))
    (some (3, 1, 5)) (.next ([1260000000000, 9000000000000], [1260000000000, 9000000000000]) (some
    (3, 1, 5)) (some (3, 5, 5)) (.next ([1125000000000], [1395000000000, -9000000000000]) (some (3,
    5, 5)) (some (3, 5, 5)) (.next ([1365000000000, -9000000000000], [2100000000000, 9000000000000])
    (some (3, 5, 5)) (some (4, 5, 5)) (.next ([1125000000000], [2655000000000]) (some (4, 5, 5))
    (some (4, 5, 5)) (.next ([315000000000], [1500000000000]) (some (4, 5, 5)) (some (4, 5, 5))
    (.next ([1530000000000], [7455000000000]) (some (4, 5, 5)) (some (4, 5, 5)) (.next
    ([1215000000000], [5955000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([0, 0],
    [1260000000000, 9000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([-135000000000,
    -9000000000000], [3915000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-990000000000, 9000000000000], [8580000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-840000000000], [3465000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2250000000000],
    [8580000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2250000000000, 0], [7320000000000,
    -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1260000000000, -9000000000000],
    [2520000000000, 18000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1395000000000,
    9000000000000], [2520000000000, -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-2100000000000, -9000000000000], [3465000000000, 0]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-2655000000000], [3780000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1500000000000],
    [1815000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-7455000000000], [8985000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5955000000000], [7170000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.terminal (some (0, 5, 3)) (some (0, 5, 3)) (some (0, 5,
    3)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan18Owner4Part1 : FanWitness := (.next ([6330000000000], [2250000000000]) (some (3, 1, 5))
    (some (3, 1, 5)) (.next ([5070000000000, -9000000000000], [2250000000000, 0]) (some (3, 1, 5))
    (some (3, 1, 5)) (.next ([1260000000000, 9000000000000], [1260000000000, 9000000000000]) (some
    (3, 1, 5)) (some (3, 5, 5)) (.next ([1125000000000], [1395000000000, -9000000000000]) (some (3,
    5, 5)) (some (3, 5, 5)) (.next ([1365000000000, -9000000000000], [2100000000000, 9000000000000])
    (some (3, 5, 5)) (some (4, 5, 5)) (.next ([1125000000000], [2655000000000]) (some (4, 5, 5))
    (some (4, 5, 5)) (.next ([420000000000, 9000000000000], [2205000000000, -9000000000000]) (some
    (4, 5, 5)) (some (4, 5, 5)) (.next ([315000000000], [1500000000000]) (some (4, 5, 5)) (some (4,
    5, 5)) (.next ([1530000000000], [7455000000000]) (some (4, 5, 5)) (some (4, 5, 5)) (.next
    ([1215000000000], [5955000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([0, 0],
    [1260000000000, 9000000000000]) (some (4, 5, 3)) (some (4, 5, 3)) (.next ([-135000000000,
    -9000000000000], [3915000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-990000000000, 9000000000000], [8580000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-840000000000], [3465000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2250000000000],
    [8580000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2250000000000, 0], [7320000000000,
    -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1260000000000, -9000000000000],
    [2520000000000, 18000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1395000000000,
    9000000000000], [2520000000000, -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-2100000000000, -9000000000000], [3465000000000, 0]) (some (0, 5, 3)) (some (0, 5, 3)) (.next
    ([-2655000000000], [3780000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-2205000000000,
    9000000000000], [2625000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-1500000000000],
    [1815000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-7455000000000], [8985000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5955000000000], [7170000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.terminal (some (0, 5, 3)) (some (0, 5, 3)) (some (0, 5,
    3)))))))))))))))))))))))))))

end Sint140000150000
end ConwaySoifer.Simplified.Certificates
