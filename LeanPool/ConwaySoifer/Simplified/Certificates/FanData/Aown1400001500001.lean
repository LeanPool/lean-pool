/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Certificates.Witness

/-! Exact fan data for Aown1400001500001. -/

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
namespace Aown140000150000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan8Owner0Part0 : FanWitness := (.next ([2280000000000], [7140000000000]) (some (8, 2, 9)) (some
    (8, 2, 9)) (.next ([2190000000000], [7140000000000]) (some (8, 2, 9)) (some (8, 2, 9)) (.next
    ([1896000000000, -5100000000000], [6747000000000, 2550000000000]) (some (8, 2, 9)) (some (8, 2,
    9)) (.next ([90000000000], [1080000000000]) (some (8, 2, 9)) (some (8, 2, 9)) (.next
    ([63000000000, -2550000000000], [1044000000000, 5100000000000]) (some (8, 2, 9)) (some (8, 2,
    9)) (.next ([0], [1080000000000]) (some (8, 2, 9)) (some (8, 2, 9)) (.next ([-27000000000,
    -2550000000000], [1134000000000, 5100000000000]) (some (0, 2, 9)) (some (0, 3, 9)) (.next
    ([-90000000000], [1170000000000]) (some (0, 3, 9)) (some (0, 3, 9)) (.next ([-330000000000],
    [750000000000]) (some (0, 3, 9)) (some (0, 3, 9)) (.next ([-687000000000, -2550000000000],
    [1464000000000, 5100000000000]) (some (0, 3, 9)) (some (0, 3, 9)) (.next ([-330000000000],
    [660000000000]) (some (0, 3, 9)) (some (0, 3, 9)) (.next ([-777000000000, -2550000000000],
    [1464000000000, 5100000000000]) (some (0, 3, 9)) (some (1, 3, 9)) (.next ([-420000000000],
    [750000000000]) (some (1, 3, 9)) (some (1, 3, 9)) (.next ([-5970000000000], [9330000000000])
    (some (1, 4, 9)) (some (1, 4, 9)) (.next ([-6060000000000], [9420000000000]) (some (1, 4, 9))
    (some (1, 4, 9)) (.next ([-5640000000000], [8670000000000]) (some (1, 4, 9)) (some (1, 4, 9))
    (.next ([-5640000000000], [8580000000000]) (some (1, 4, 9)) (some (1, 4, 9)) (.next
    ([-6720000000000], [9750000000000]) (some (1, 4, 9)) (some (1, 4, 9)) (.next ([-6033000000000,
    2550000000000], [8286000000000, -5100000000000]) (some (1, 4, 9)) (some (1, 4, 9)) (.next
    ([-7140000000000], [9420000000000]) (some (1, 4, 9)) (some (1, 4, 9)) (.next ([-7140000000000],
    [9330000000000]) (some (1, 4, 9)) (some (1, 4, 9)) (.next ([-6747000000000, -2550000000000],
    [8643000000000, -2550000000000]) (some (1, 4, 9)) (some (1, 4, 9)) (.next ([-1080000000000],
    [1170000000000]) (some (1, 4, 9)) (some (1, 9, 9)) (.next ([-1044000000000, -5100000000000],
    [1107000000000, 2550000000000]) (some (1, 9, 9)) (some (1, 9, 9)) (.terminal (some (1, 9, 9))
    (some (1, 9, 9)) (some (1, 9, 9)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan9Owner0Part0 : FanWitness := (.next ([330000000000], [330000000000]) (some (7, 9, 9)) (some
    (7, 9, 9)) (.next ([687000000000, 2550000000000], [777000000000, 2550000000000]) (some (7, 9,
    9)) (some (8, 9, 9)) (.next ([330000000000], [420000000000]) (some (8, 9, 9)) (some (8, 9, 9))
    (.next ([90000000000], [1080000000000]) (some (8, 9, 9)) (some (8, 9, 9)) (.next ([63000000000,
    -2550000000000], [1044000000000, 5100000000000]) (some (8, 9, 9)) (some (8, 9, 9)) (.next ([0],
    [1080000000000]) (some (8, 9, 9)) (some (8, 9, 9)) (.next ([-27000000000, -2550000000000],
    [1134000000000, 5100000000000]) (some (0, 9, 9)) (some (0, 9, 9)) (.next ([-90000000000],
    [1170000000000]) (some (0, 9, 9)) (some (0, 9, 9)) (.next ([-1896000000000, 5100000000000],
    [8643000000000, -2550000000000]) (some (0, 9, 9)) (some (0, 9, 9)) (.next ([-2190000000000],
    [9330000000000]) (some (0, 9, 5)) (some (0, 9, 5)) (.next ([-2280000000000], [9420000000000])
    (some (0, 9, 5)) (some (0, 9, 5)) (.next ([-2253000000000, 2550000000000], [8286000000000,
    -5100000000000]) (some (0, 9, 5)) (some (0, 9, 5)) (.next ([-2940000000000], [9750000000000])
    (some (0, 9, 5)) (some (0, 9, 5)) (.next ([-3030000000000], [9750000000000]) (some (0, 9, 5))
    (some (0, 9, 5)) (.next ([-2940000000000], [8580000000000]) (some (0, 9, 5)) (some (0, 9, 5))
    (.next ([-3030000000000], [8670000000000]) (some (0, 9, 5)) (some (0, 9, 5)) (.next
    ([-3360000000000], [9420000000000]) (some (0, 9, 5)) (some (0, 9, 5)) (.next ([-330000000000],
    [750000000000]) (some (0, 9, 5)) (some (0, 9, 5)) (.next ([-687000000000, -2550000000000],
    [1464000000000, 5100000000000]) (some (0, 9, 5)) (some (0, 9, 6)) (.next ([-330000000000],
    [660000000000]) (some (0, 9, 6)) (some (0, 9, 6)) (.next ([-777000000000, -2550000000000],
    [1464000000000, 5100000000000]) (some (0, 9, 6)) (some (1, 9, 6)) (.next ([-420000000000],
    [750000000000]) (some (1, 9, 6)) (some (1, 9, 6)) (.next ([-1080000000000], [1170000000000])
    (some (1, 9, 6)) (some (1, 9, 6)) (.next ([-1044000000000, -5100000000000], [1107000000000,
    2550000000000]) (some (1, 9, 6)) (some (1, 9, 6)) (.terminal (some (1, 9, 6)) (some (1, 9, 6))
    (some (1, 9, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan13Owner0Part0 : FanWitness := (.next ([420000000000], [1740000000000]) (some (7, 2, 8)) (some
    (7, 2, 8)) (.next ([330000000000], [1830000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([90000000000], [1080000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([0], [1080000000000])
    (some (7, 2, 8)) (some (7, 2, 8)) (.next ([-90000000000], [1170000000000]) (some (0, 2, 8))
    (some (0, 3, 8)) (.next ([-330000000000], [2160000000000]) (some (0, 3, 8)) (some (0, 3, 8))
    (.next ([-750000000000], [1830000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([-750000000000], [1740000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-330000000000],
    [750000000000]) (some (0, 3, 8)) (some (0, 4, 8)) (.next ([-330000000000], [660000000000]) (some
    (0, 4, 8)) (some (0, 4, 8)) (.next ([-420000000000], [750000000000]) (some (0, 4, 8)) (some (1,
    4, 8)) (.next ([-990000000000], [1740000000000]) (some (1, 4, 8)) (some (1, 4, 8)) (.next
    ([-1080000000000], [1830000000000]) (some (1, 4, 8)) (some (1, 4, 8)) (.next ([-5685000000000],
    [9330000000000]) (some (1, 4, 8)) (some (1, 4, 8)) (.next ([-5775000000000], [9420000000000])
    (some (1, 4, 8)) (some (1, 4, 8)) (.next ([-5355000000000], [8670000000000]) (some (1, 4, 8))
    (some (1, 4, 8)) (.next ([-5355000000000], [8580000000000]) (some (1, 4, 8)) (some (1, 4, 8))
    (.next ([-6435000000000], [9750000000000]) (some (1, 4, 8)) (some (1, 4, 8)) (.next
    ([-6855000000000], [9420000000000]) (some (1, 4, 8)) (some (1, 4, 8)) (.next ([-6855000000000],
    [9330000000000]) (some (1, 4, 8)) (some (1, 4, 8)) (.next ([-6105000000000], [7590000000000])
    (some (1, 4, 8)) (some (1, 4, 8)) (.next ([-1740000000000], [2160000000000]) (some (1, 4, 8))
    (some (1, 8, 8)) (.next ([-1830000000000], [2160000000000]) (some (1, 8, 8)) (some (1, 8, 8))
    (.next ([-1080000000000], [1170000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.terminal (some
    (1, 8, 8)) (some (1, 8, 8)) (some (1, 8, 8)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan14Owner0Part0 : FanWitness := (.next ([420000000000], [1740000000000]) (some (7, 2, 8)) (some
    (7, 2, 8)) (.next ([330000000000], [1830000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([90000000000], [1080000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([0], [1080000000000])
    (some (7, 2, 8)) (some (7, 2, 8)) (.next ([-90000000000], [1170000000000]) (some (0, 2, 8))
    (some (0, 3, 8)) (.next ([-690000000000], [8295000000000]) (some (0, 3, 8)) (some (0, 3, 8))
    (.next ([-690000000000], [8205000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([-1020000000000], [8955000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-1110000000000],
    [9045000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-330000000000], [2160000000000])
    (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-1770000000000], [9375000000000]) (some (0, 3, 8))
    (some (0, 3, 8)) (.next ([-1440000000000], [7215000000000]) (some (0, 3, 8)) (some (0, 3, 8))
    (.next ([-2190000000000], [9045000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([-2190000000000], [8955000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-750000000000],
    [1830000000000]) (some (0, 3, 8)) (some (0, 8, 8)) (.next ([-750000000000], [1740000000000])
    (some (0, 8, 8)) (some (0, 8, 8)) (.next ([-330000000000], [750000000000]) (some (0, 8, 8))
    (some (0, 8, 8)) (.next ([-330000000000], [660000000000]) (some (0, 8, 8)) (some (0, 8, 8))
    (.next ([-420000000000], [750000000000]) (some (0, 8, 8)) (some (1, 8, 8)) (.next
    ([-990000000000], [1740000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.next ([-1080000000000],
    [1830000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.next ([-1740000000000], [2160000000000])
    (some (1, 8, 8)) (some (1, 8, 8)) (.next ([-1830000000000], [2160000000000]) (some (1, 8, 8))
    (some (1, 8, 8)) (.next ([-1080000000000], [1170000000000]) (some (1, 8, 8)) (some (1, 8, 8))
    (.terminal (some (1, 8, 8)) (some (1, 8, 8)) (some (1, 8, 8)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan15Owner0Part0 : FanWitness := (.next ([420000000000], [1740000000000]) (some (7, 2, 8)) (some
    (7, 2, 8)) (.next ([330000000000], [1830000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next
    ([90000000000], [1080000000000]) (some (7, 2, 8)) (some (7, 2, 8)) (.next ([0], [1080000000000])
    (some (7, 2, 8)) (some (7, 2, 8)) (.next ([-375000000000], [8250000000000]) (some (0, 2, 8))
    (some (0, 3, 8)) (.next ([-375000000000], [8160000000000]) (some (0, 3, 8)) (some (0, 3, 8))
    (.next ([-90000000000], [1170000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([-705000000000], [8910000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-795000000000],
    [9000000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-330000000000], [2160000000000])
    (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-1455000000000], [9330000000000]) (some (0, 3, 8))
    (some (0, 3, 8)) (.next ([-1125000000000], [7170000000000]) (some (0, 3, 8)) (some (0, 3, 8))
    (.next ([-1875000000000], [9000000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next
    ([-1875000000000], [8910000000000]) (some (0, 3, 8)) (some (0, 3, 8)) (.next ([-750000000000],
    [1830000000000]) (some (0, 3, 8)) (some (0, 8, 8)) (.next ([-750000000000], [1740000000000])
    (some (0, 8, 8)) (some (0, 8, 8)) (.next ([-330000000000], [750000000000]) (some (0, 8, 8))
    (some (0, 8, 8)) (.next ([-330000000000], [660000000000]) (some (0, 8, 8)) (some (0, 8, 8))
    (.next ([-420000000000], [750000000000]) (some (0, 8, 8)) (some (1, 8, 8)) (.next
    ([-990000000000], [1740000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.next ([-1080000000000],
    [1830000000000]) (some (1, 8, 8)) (some (1, 8, 8)) (.next ([-1740000000000], [2160000000000])
    (some (1, 8, 8)) (some (1, 8, 8)) (.next ([-1830000000000], [2160000000000]) (some (1, 8, 8))
    (some (1, 8, 8)) (.next ([-1080000000000], [1170000000000]) (some (1, 8, 8)) (some (1, 8, 8))
    (.terminal (some (1, 8, 8)) (some (1, 8, 8)) (some (1, 8, 8)))))))))))))))))))))))))))

end Aown140000150000
end ConwaySoifer.Simplified.Certificates
