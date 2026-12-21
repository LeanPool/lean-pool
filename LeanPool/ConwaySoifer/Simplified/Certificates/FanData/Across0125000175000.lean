/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Certificates.Witness

/-! Exact fan data for Across0125000175000. -/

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
namespace Across012500017500

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan4Owner0Part0 : FanWitness := (.next ([7875000000000], [900000000000]) (some (5, 1, 3)) (some
    (5, 1, 3)) (.next ([298687500000, 5895000000000], [113156250000, -2947500000000]) (some (5, 1,
    3)) (some (5, 1, 3)) (.next ([261843750000, 2947500000000], [186843750000, 2947500000000]) (some
    (5, 1, 3)) (some (5, 1, 3)) (.next ([36843750000, 2947500000000], [36843750000, 2947500000000])
    (some (5, 1, 3)) (some (5, 1, 3)) (.next ([188156250000, -2947500000000], [223687500000,
    5895000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([151312500000, -5895000000000],
    [186843750000, 2947500000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([150000000000],
    [375000000000]) (some (0, 2, 3)) (some (0, 6, 3)) (.next ([0, 0], [110531250000, 8842500000000])
    (some (0, 6, 3)) (some (0, 6, 4)) (.next ([-76312500000, 5895000000000], [8738156250000,
    -2947500000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-113156250000, 2947500000000],
    [8811843750000, 2947500000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-186843750000,
    -2947500000000], [8848687500000, 5895000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-223687500000, -5895000000000], [8811843750000, 2947500000000]) (some (0, 6, 4)) (some (0, 6,
    4)) (.next ([-375000000000], [8625000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-601312500000, 5895000000000], [8888156250000, -2947500000000]) (some (0, 3, 4)) (some (0, 3,
    4)) (.next ([-638156250000, 2947500000000], [8961843750000, 2947500000000]) (some (0, 3, 4))
    (some (0, 3, 4)) (.next ([-711843750000, -2947500000000], [8998687500000, 5895000000000]) (some
    (0, 3, 4)) (some (0, 3, 4)) (.next ([-748687500000, -5895000000000], [8961843750000,
    2947500000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next ([-900000000000], [8775000000000])
    (some (0, 3, 4)) (some (0, 3, 4)) (.next ([-113156250000, 2947500000000], [411843750000,
    2947500000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next ([-186843750000, -2947500000000],
    [448687500000, 5895000000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next ([-36843750000,
    -2947500000000], [73687500000, 5895000000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next
    ([-223687500000, -5895000000000], [411843750000, 2947500000000]) (some (0, 3, 4)) (some (1, 3,
    4)) (.next ([-186843750000, -2947500000000], [338156250000, -2947500000000]) (some (1, 3, 4))
    (some (1, 3, 4)) (.next ([-375000000000], [525000000000]) (some (1, 3, 4)) (some (1, 3, 4))
    (.terminal (some (1, 3, 4)) (some (1, 3, 4)) (some (1, 3, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan5Owner0Part0 : FanWitness := (.next ([8286843750000, 2947500000000], [601312500000,
    -5895000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([8323687500000, 5895000000000],
    [638156250000, -2947500000000]) (some (4, 1, 3)) (some (5, 1, 3)) (.next ([8286843750000,
    2947500000000], [711843750000, 2947500000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next
    ([8213156250000, -2947500000000], [748687500000, 5895000000000]) (some (5, 1, 3)) (some (5, 1,
    3)) (.next ([5250000000000], [712500000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next
    ([36843750000, 2947500000000], [36843750000, 2947500000000]) (some (5, 1, 3)) (some (5, 1, 3))
    (.next ([150000000000], [375000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([111187500000,
    5895000000000], [2925656250000, -2947500000000]) (some (0, 2, 3)) (some (0, 2, 4)) (.next
    ([74343750000, 2947500000000], [2999343750000, 2947500000000]) (some (0, 2, 4)) (some (0, 2, 4))
    (.next ([0, 0], [110531250000, 8842500000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
    ([-76312500000, 5895000000000], [8738156250000, -2947500000000]) (some (0, 2, 4)) (some (0, 2,
    4)) (.next ([-113156250000, 2947500000000], [8811843750000, 2947500000000]) (some (0, 2, 4))
    (some (0, 2, 4)) (.next ([-186843750000, -2947500000000], [8848687500000, 5895000000000]) (some
    (0, 2, 4)) (some (0, 6, 4)) (.next ([-223687500000, -5895000000000], [8811843750000,
    2947500000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-187500000000], [5812500000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-601312500000, 5895000000000], [8888156250000,
    -2947500000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next ([-638156250000, 2947500000000],
    [8961843750000, 2947500000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next ([-711843750000,
    -2947500000000], [8998687500000, 5895000000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next
    ([-748687500000, -5895000000000], [8961843750000, 2947500000000]) (some (0, 3, 4)) (some (0, 3,
    4)) (.next ([-712500000000], [5962500000000]) (some (0, 3, 4)) (some (0, 3, 4)) (.next
    ([-36843750000, -2947500000000], [73687500000, 5895000000000]) (some (0, 3, 4)) (some (0, 3, 4))
    (.next ([-375000000000], [525000000000]) (some (0, 3, 4)) (some (1, 3, 4)) (.next
    ([-2925656250000, 2947500000000], [3036843750000, 2947500000000]) (some (1, 3, 4)) (some (1, 3,
    4)) (.next ([-2999343750000, -2947500000000], [3073687500000, 5895000000000]) (some (1, 3, 4))
    (some (1, 3, 4)) (.terminal (some (1, 3, 4)) (some (1, 3, 4)) (some (1, 3,
    4)))))))))))))))))))))))))))

end Across012500017500
end ConwaySoifer.Simplified.Certificates
