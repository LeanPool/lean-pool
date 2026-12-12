/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext180000190000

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
namespace Sext180000190000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan50Owner5Part0 : FanWitness := (.next ([750000000000], [1620000000000]) (some (5, 1, 2)) (some
    (5, 1, 2)) (.next ([2370000000000], [5460000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([2055000000000], [5685000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1485000000000],
    [5010000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1620000000000, 9000000000000],
    [6210000000000, 0]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1605000000000], [7020000000000])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([810000000000], [6255000000000]) (some (5, 1, 2))
    (some (5, 1, 5)) (.next ([735000000000, 9000000000000], [5760000000000, 0]) (some (4, 1, 5))
    (some (4, 1, 5)) (.next ([810000000000, 9000000000000], [7005000000000, -9000000000000]) (some
    (4, 1, 5)) (some (4, 1, 5)) (.next ([0, 9000000000000], [750000000000, -9000000000000]) (some
    (4, 1, 5)) (some (4, 1, 5)) (.next ([0, 0], [1620000000000, 9000000000000]) (some (0, 1, 5))
    (some (0, 1, 5)) (.next ([-810000000000], [8625000000000]) (some (0, 1, 5)) (some (0, 2, 5))
    (.next ([-885000000000], [5760000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-450000000000], [1335000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1620000000000],
    [2370000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5460000000000], [7830000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5685000000000], [7740000000000]) (some (0, 2, 5))
    (some (0, 2, 5)) (.next ([-5010000000000], [6495000000000]) (some (0, 2, 5)) (some (0, 2, 5))
    (.next ([-6210000000000, 0], [7830000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5))
    (.next ([-7020000000000], [8625000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-6255000000000], [7065000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5760000000000,
    0], [6495000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7005000000000,
    9000000000000], [7815000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-750000000000,
    9000000000000], [750000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2, 5))
    (some (0, 2, 5)) (some (0, 2, 5)))))))))))))))))))))))))))

end Sext180000190000
end ConwaySoifer.Simplified.Certificates
