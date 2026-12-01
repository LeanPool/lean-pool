/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown200000210000

/-! Shared orientation-fan witness data for `Aown2000002100000`. -/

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
namespace Aown200000210000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan7Owner0Part0 : FanWitness := (.next ([501000000000, -2370000000000], [573000000000,
    4740000000000]) (some (8, 2, 10)) (some (9, 3, 10)) (.next ([375000000000], [600000000000])
    (some (9, 3, 10)) (some (9, 3, 10)) (.next ([225000000000], [1350000000000]) (some (9, 3, 10))
    (some (9, 3, 10)) (.next ([126000000000, -2370000000000], [1323000000000, 4740000000000]) (some
    (9, 3, 10)) (some (9, 3, 10)) (.next ([0], [1350000000000]) (some (9, 3, 10)) (some (9, 3, 10))
    (.next ([-99000000000, -2370000000000], [1548000000000, 4740000000000]) (some (0, 3, 10)) (some
    (0, 4, 10)) (.next ([-225000000000], [1575000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-2700000000000], [8625000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-2727000000000,
    4740000000000], [8526000000000, -2370000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-3075000000000], [9375000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-3300000000000], [9600000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-375000000000],
    [975000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-3201000000000, 2370000000000],
    [8052000000000, -4740000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4050000000000],
    [9975000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4275000000000], [9975000000000])
    (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-849000000000, -2370000000000], [1923000000000,
    4740000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4650000000000], [9600000000000])
    (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4149000000000, -2370000000000], [8526000000000,
    -2370000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4650000000000], [9375000000000])
    (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-375000000000], [750000000000]) (some (0, 4, 10))
    (some (0, 10, 10)) (.next ([-573000000000, -4740000000000], [1074000000000, 2370000000000])
    (some (0, 10, 10)) (some (1, 10, 10)) (.next ([-600000000000], [975000000000]) (some (1, 10,
    10)) (some (1, 10, 10)) (.next ([-1350000000000], [1575000000000]) (some (1, 10, 10)) (some (1,
    10, 10)) (.next ([-1323000000000, -4740000000000], [1449000000000, 2370000000000]) (some (1, 10,
    10)) (some (1, 10, 10)) (.terminal (some (1, 10, 10)) (some (1, 10, 10)) (some (1, 10,
    10)))))))))))))))))))))))))))

end Aown200000210000
end ConwaySoifer.Simplified.Certificates
