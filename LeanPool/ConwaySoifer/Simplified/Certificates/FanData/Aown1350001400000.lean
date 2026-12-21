/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Certificates.Witness

/-! Exact fan data for Aown1350001400000. -/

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
namespace Aown135000140000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan1Owner0Part0 : FanWitness := (.next ([348300000000, 2580000000000], [348300000000,
    2580000000000]) (some (7, 1, 7)) (some (7, 1, 7)) (.next ([126600000000, 5160000000000],
    [221700000000, -2580000000000]) (some (7, 1, 7)) (some (7, 2, 7)) (.next ([3231600000000,
    5160000000000], [6116700000000, -2580000000000]) (some (7, 2, 7)) (some (7, 2, 7)) (.next
    ([2883300000000, 2580000000000], [5768400000000, -5160000000000]) (some (0, 2, 7)) (some (0, 2,
    7)) (.next ([2883300000000, 2580000000000], [6813300000000, 2580000000000]) (some (0, 2, 7))
    (some (0, 2, 7)) (.next ([348300000000, 2580000000000], [918300000000, 2580000000000]) (some (0,
    2, 7)) (some (0, 2, 7)) (.next ([2186700000000, -2580000000000], [6116700000000,
    -2580000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([2186700000000, -2580000000000],
    [7161600000000, 5160000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([1965000000000],
    [7035000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([1838400000000, -5160000000000],
    [6813300000000, 2580000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([0, 0],
    [1044900000000, 7740000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-221700000000,
    2580000000000], [918300000000, 2580000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
    ([-348300000000, -2580000000000], [1266600000000, 5160000000000]) (some (0, 2, 7)) (some (0, 2,
    7)) (.next ([-126600000000, -5160000000000], [348300000000, 2580000000000]) (some (0, 2, 7))
    (some (0, 2, 7)) (.next ([-348300000000, -2580000000000], [696600000000, 5160000000000]) (some
    (0, 2, 7)) (some (0, 3, 7)) (.next ([-221700000000, 2580000000000], [348300000000,
    2580000000000]) (some (0, 3, 7)) (some (1, 3, 7)) (.next ([-6116700000000, 2580000000000],
    [9348300000000, 2580000000000]) (some (1, 3, 7)) (some (1, 4, 7)) (.next ([-5768400000000,
    5160000000000], [8651700000000, -2580000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next
    ([-6813300000000, -2580000000000], [9696600000000, 5160000000000]) (some (1, 4, 7)) (some (1, 4,
    7)) (.next ([-918300000000, -2580000000000], [1266600000000, 5160000000000]) (some (1, 4, 7))
    (some (1, 4, 7)) (.next ([-6116700000000, 2580000000000], [8303400000000, -5160000000000]) (some
    (1, 4, 7)) (some (1, 4, 7)) (.next ([-7161600000000, -5160000000000], [9348300000000,
    2580000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-7035000000000], [9000000000000])
    (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-6813300000000, -2580000000000], [8651700000000,
    -2580000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.terminal (some (1, 4, 7)) (some (1, 7, 7))
    (some (1, 7, 7)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan2Owner0Part0 : FanWitness := (.next ([6983250000000], [1409250000000]) (some (6, 1, 7)) (some
    (6, 1, 7)) (.next ([7204950000000, -2580000000000], [1535850000000, 5160000000000]) (some (6, 1,
    7)) (some (6, 1, 7)) (.next ([696600000000, 5160000000000], [221700000000, -2580000000000])
    (some (6, 1, 7)) (some (6, 1, 7)) (.next ([918300000000, 2580000000000], [348300000000,
    2580000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([221700000000, -2580000000000],
    [126600000000, 5160000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next ([348300000000,
    2580000000000], [348300000000, 2580000000000]) (some (6, 1, 7)) (some (6, 1, 7)) (.next
    ([126600000000, 5160000000000], [221700000000, -2580000000000]) (some (0, 1, 7)) (some (0, 2,
    7)) (.next ([348300000000, 2580000000000], [918300000000, 2580000000000]) (some (0, 2, 7)) (some
    (0, 2, 7)) (.next ([221700000000, -2580000000000], [696600000000, 5160000000000]) (some (0, 2,
    7)) (some (0, 2, 7)) (.next ([0, 0], [1044900000000, 7740000000000]) (some (0, 2, 7)) (some (0,
    2, 7)) (.next ([-142650000000, 5160000000000], [8044200000000, -2580000000000]) (some (0, 2, 7))
    (some (0, 2, 7)) (.next ([-490950000000, 2580000000000], [8740800000000, 2580000000000]) (some
    (0, 2, 7)) (some (0, 2, 7)) (.next ([-490950000000, 2580000000000], [7695900000000,
    -5160000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-1187550000000, -2580000000000],
    [9089100000000, 5160000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-1187550000000,
    -2580000000000], [8044200000000, -2580000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
    ([-1409250000000], [8392500000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next ([-1535850000000,
    -5160000000000], [8740800000000, 2580000000000]) (some (0, 2, 7)) (some (0, 2, 7)) (.next
    ([-221700000000, 2580000000000], [918300000000, 2580000000000]) (some (0, 2, 7)) (some (0, 7,
    7)) (.next ([-348300000000, -2580000000000], [1266600000000, 5160000000000]) (some (0, 7, 7))
    (some (0, 7, 7)) (.next ([-126600000000, -5160000000000], [348300000000, 2580000000000]) (some
    (0, 7, 7)) (some (0, 7, 7)) (.next ([-348300000000, -2580000000000], [696600000000,
    5160000000000]) (some (0, 7, 7)) (some (0, 7, 7)) (.next ([-221700000000, 2580000000000],
    [348300000000, 2580000000000]) (some (0, 7, 7)) (some (1, 7, 7)) (.next ([-918300000000,
    -2580000000000], [1266600000000, 5160000000000]) (some (1, 7, 7)) (some (1, 7, 7)) (.next
    ([-696600000000, -5160000000000], [918300000000, 2580000000000]) (some (1, 7, 7)) (some (1, 7,
    7)) (.terminal (some (1, 7, 7)) (some (1, 7, 7)) (some (1, 7, 7)))))))))))))))))))))))))))

end Aown135000140000
end ConwaySoifer.Simplified.Certificates
