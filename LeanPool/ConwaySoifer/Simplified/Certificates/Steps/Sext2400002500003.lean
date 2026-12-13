/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext240000250000

/-!
# Sext 240000 250000 3

Kernel-checked forced assignments and closed-interval exclusions.
-/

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext240000250000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext240000250000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan24Owner0Part0 : FanWitness := (.next ([-315000000000], [1845000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) (.next ([-1470000000000], [7275000000000]) (some (10, 3, 6)) (some (10, 3, 6))
    (.next ([-1485000000000], [6720000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-1485000000000], [6405000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-915000000000],
    [3915000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-1320000000000], [5040000000000])
    (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-1875000000000], [6870000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) (.next ([-1320000000000], [4725000000000]) (some (10, 3, 6)) (some (10, 3, 6))
    (.next ([-1875000000000], [6555000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-810000000000], [2250000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-4680000000000],
    [10125000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-5070000000000],
    [10275000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-405000000000], [810000000000])
    (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-240000000000], [390000000000]) (some (10, 3, 6))
    (some (10, 3, 7)) (.next ([-720000000000], [1125000000000]) (some (10, 3, 7)) (some (10, 4, 7))
    (.next ([-1530000000000], [1845000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-3195000000000], [3720000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-5280000000000], [6045000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-5595000000000], [6360000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-5430000000000], [5805000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-3195000000000], [3405000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-5745000000000], [6120000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-6405000000000], [6765000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.next
    ([-6720000000000], [6765000000000]) (some (10, 4, 7)) (some (10, 4, 7)) (.terminal (some (10, 4,
    7)) (some (10, 4, 7)) (some (10, 4, 7)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan24Owner0Part1 : FanWitness := (.next ([1440000000000], [810000000000]) (some (10, 10, 4))
    (some (10, 10, 4)) (.next ([5445000000000], [4680000000000]) (some (10, 10, 4)) (some (10, 10,
    4)) (.next ([5205000000000], [5070000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next
    ([405000000000], [405000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([150000000000],
    [240000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([405000000000], [720000000000])
    (some (10, 3, 4)) (some (10, 3, 4)) (.next ([315000000000], [1530000000000]) (some (10, 3, 4))
    (some (10, 3, 4)) (.next ([525000000000], [3195000000000]) (some (10, 3, 4)) (some (10, 3, 4))
    (.next ([765000000000], [5280000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next
    ([765000000000], [5595000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([375000000000],
    [5430000000000]) (some (10, 3, 4)) (some (10, 3, 4)) (.next ([210000000000], [3195000000000])
    (some (10, 3, 4)) (some (10, 3, 5)) (.next ([375000000000], [5745000000000]) (some (10, 3, 5))
    (some (10, 3, 5)) (.next ([360000000000], [6405000000000]) (some (10, 3, 5)) (some (10, 3, 5))
    (.next ([45000000000], [6720000000000]) (some (10, 3, 5)) (some (10, 3, 5)) (.next ([0],
    [1845000000000]) (some (10, 3, 5)) (some (10, 3, 5)) (.next ([-30000000000], [6555000000000])
    (some (10, 3, 5)) (some (10, 3, 6)) (.next ([-345000000000], [6870000000000]) (some (10, 3, 6))
    (some (10, 3, 6)) (.next ([-765000000000], [7125000000000]) (some (10, 3, 6)) (some (10, 3, 6))
    (.next ([-600000000000], [5445000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-1080000000000], [7125000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next
    ([-1155000000000], [7275000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-600000000000],
    [3600000000000]) (some (10, 3, 6)) (some (10, 3, 6)) (.next ([-915000000000], [5445000000000])
    (some (10, 3, 6)) (some (10, 3, 6)) fan24Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan24Owner3Part0 : FanWitness := (.next ([468000000000], [4320000000000]) (some (5, 6, 4)) (some
    (5, 6, 4)) (.next ([390000000000], [4125000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next
    ([360000000000], [3960000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([108000000000],
    [3462000000000]) (some (5, 6, 4)) (some (5, 6, 4)) (.next ([0], [2160000000000, 9000000000000])
    (some (5, 6, 4)) (some (5, 6, 4)) (.next ([-87000000000], [3492000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-555000000000], [4407000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-750000000000], [4680000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-915000000000], [4875000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2715000000000,
    9000000000000], [9195000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-750000000000],
    [2520000000000, -9000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-915000000000],
    [2715000000000, -9000000000000]) (some (0, 6, 4)) (some (1, 6, 4)) (.next ([-1692000000000,
    -9000000000000], [4320000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-2160000000000,
    9000000000000], [4788000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-2160000000000,
    -9000000000000], [4320000000000, 18000000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next
    ([-4875000000000], [9195000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-4875000000000],
    [7035000000000, -9000000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-4680000000000, 0],
    [6090000000000, 9000000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-4875000000000, 0],
    [6120000000000, 9000000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-165000000000],
    [195000000000]) (some (1, 6, 4)) (some (1, 6, 4)) (.next ([-4320000000000], [4788000000000])
    (some (1, 6, 4)) (some (2, 6, 4)) (.next ([-4125000000000], [4515000000000]) (some (2, 6, 4))
    (some (2, 6, 4)) (.next ([-3960000000000], [4320000000000]) (some (2, 6, 4)) (some (2, 6, 4))
    (.next ([-3462000000000], [3570000000000]) (some (2, 6, 4)) (some (6, 6, 4)) (.terminal (some
    (6, 6, 4)) (some (6, 6, 4)) (some (6, 6, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan25Owner3Part0 : FanWitness := (.next ([1410000000000, 9000000000000], [4680000000000]) (some
    (5, 2, 6)) (some (5, 2, 6)) (.next ([1245000000000, 9000000000000], [4875000000000]) (some (5,
    2, 6)) (some (5, 2, 6)) (.next ([30000000000], [165000000000]) (some (5, 2, 6)) (some (5, 2, 6))
    (.next ([870000000000], [4788000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
    ([468000000000], [4320000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([108000000000],
    [3462000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next ([0], [2160000000000, 9000000000000])
    (some (5, 2, 6)) (some (5, 2, 6)) (.next ([-87000000000], [3492000000000]) (some (0, 2, 6))
    (some (0, 2, 6)) (.next ([-750000000000], [4680000000000]) (some (0, 2, 6)) (some (0, 3, 6))
    (.next ([-915000000000], [4875000000000]) (some (0, 3, 6)) (some (0, 3, 6)) (.next
    ([-2160000000000, -9000000000000], [7350000000000, 9000000000000]) (some (0, 3, 6)) (some (0, 3,
    6)) (.next ([-750000000000], [2520000000000, -9000000000000]) (some (0, 3, 6)) (some (0, 3, 6))
    (.next ([-915000000000], [2715000000000, -9000000000000]) (some (0, 3, 6)) (some (1, 3, 6))
    (.next ([-1692000000000, -9000000000000], [4320000000000]) (some (1, 3, 6)) (some (1, 3, 6))
    (.next ([-2160000000000, 9000000000000], [4788000000000]) (some (1, 3, 6)) (some (1, 3, 6))
    (.next ([-2160000000000, -9000000000000], [4320000000000, 18000000000000]) (some (1, 3, 6))
    (some (1, 3, 6)) (.next ([-4680000000000], [9120000000000]) (some (1, 3, 6)) (some (1, 3, 6))
    (.next ([-4875000000000], [9150000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-4680000000000, 0], [6090000000000, 9000000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-4875000000000, 0], [6120000000000, 9000000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next
    ([-165000000000], [195000000000]) (some (1, 3, 6)) (some (1, 3, 6)) (.next ([-4788000000000],
    [5658000000000]) (some (1, 3, 6)) (some (2, 3, 6)) (.next ([-4320000000000], [4788000000000])
    (some (2, 3, 6)) (some (2, 6, 6)) (.next ([-3462000000000], [3570000000000]) (some (2, 6, 6))
    (some (2, 6, 6)) (.terminal (some (2, 6, 6)) (some (2, 6, 4)) (some (2, 6,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan26Owner5Part0 : FanWitness := (.next ([7530000000000], [975000000000]) (some (5, 1, 5)) (some
    (5, 1, 5)) (.next ([7785000000000, 9000000000000], [1440000000000, -9000000000000]) (some (4, 1,
    5)) (some (4, 1, 5)) (.next ([375000000000], [105000000000]) (some (4, 1, 5)) (some (4, 1, 5))
    (.next ([5625000000000], [3600000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next
    ([255000000000, 9000000000000], [465000000000, -9000000000000]) (some (4, 1, 5)) (some (4, 1,
    5)) (.next ([2250000000000], [4680000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([2160000000000, 9000000000000], [5505000000000, 0]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([720000000000], [1905000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([1785000000000,
    9000000000000], [5400000000000, 0]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([600000000000],
    [3225000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([120000000000], [3600000000000])
    (some (0, 1, 5)) (some (0, 1, 5)) (.next ([0, 0], [2160000000000, 9000000000000]) (some (0, 1,
    5)) (some (0, 1, 5)) (.next ([-375000000000], [5400000000000]) (some (0, 1, 5)) (some (0, 2, 5))
    (.next ([-975000000000], [8505000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-1440000000000, 9000000000000], [9225000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-105000000000], [480000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-3600000000000],
    [9225000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-465000000000, 9000000000000],
    [720000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-4680000000000], [6930000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5505000000000, 0], [7665000000000, 9000000000000])
    (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-1905000000000], [2625000000000]) (some (0, 2, 5))
    (some (0, 2, 5)) (.next ([-5400000000000, 0], [7185000000000, 9000000000000]) (some (0, 2, 5))
    (some (0, 2, 5)) (.next ([-3225000000000], [3825000000000]) (some (0, 2, 5)) (some (0, 2, 5))
    (.next ([-3600000000000], [3720000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some
    (0, 2, 5)) (some (0, 5, 5)) (some (0, 5, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan28Owner4Part0 : FanWitness := (.next ([4875000000000], [3660000000000]) (some (5, 1, 3))
    (some (5, 1, 3)) (.next ([2355000000000, 9000000000000], [2520000000000, -9000000000000]) (some
    (5, 1, 3)) (some (5, 1, 3)) (.next ([2160000000000, 9000000000000], [4215000000000]) (some (5,
    1, 3)) (some (5, 1, 3)) (.next ([555000000000], [2160000000000, -9000000000000]) (some (5, 1,
    3)) (some (5, 1, 3)) (.next ([660000000000], [3495000000000]) (some (4, 1, 3)) (some (4, 1, 3))
    (.next ([720000000000], [4155000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
    ([720000000000], [4320000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([660000000000],
    [4020000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([555000000000], [4320000000000])
    (some (4, 1, 3)) (some (4, 1, 3)) (.next ([195000000000], [4320000000000]) (some (4, 1, 3))
    (some (4, 1, 3)) (.next ([195000000000], [4680000000000]) (some (4, 1, 3)) (some (4, 1, 5))
    (.next ([0], [4215000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([-1995000000000,
    9000000000000], [4875000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3660000000000],
    [8535000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-2520000000000, 9000000000000],
    [4875000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-4215000000000], [6375000000000,
    9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-2160000000000, 9000000000000],
    [2715000000000, -9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3495000000000],
    [4155000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-4155000000000], [4875000000000])
    (some (0, 1, 5)) (some (0, 2, 5)) (.next ([-4320000000000], [5040000000000]) (some (0, 2, 5))
    (some (0, 2, 5)) (.next ([-4020000000000], [4680000000000]) (some (0, 2, 5)) (some (0, 2, 5))
    (.next ([-4320000000000], [4875000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
    ([-4320000000000], [4515000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-4680000000000],
    [4875000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2, 5)) (some (0, 2, 5))
    (some (0, 2, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan30Owner0Part0 : FanWitness := (.next ([-1875000000000], [6870000000000]) (some (11, 4, 7))
    (some (11, 4, 7)) (.next ([-1875000000000], [6555000000000]) (some (11, 4, 7)) (some (11, 4, 7))
    (.next ([-810000000000], [2250000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next
    ([-1125000000000], [3105000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-720000000000],
    [1980000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-1125000000000], [2790000000000])
    (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-405000000000], [810000000000]) (some (11, 4, 7))
    (some (11, 4, 11)) (.next ([-1665000000000], [2790000000000]) (some (11, 4, 11)) (some (11, 4,
    11)) (.next ([-240000000000], [390000000000]) (some (1, 4, 11)) (some (1, 4, 11)) (.next
    ([-1260000000000], [1980000000000]) (some (1, 4, 11)) (some (1, 5, 11)) (.next
    ([-1980000000000], [3105000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next ([-720000000000],
    [1125000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next ([-1260000000000], [1665000000000])
    (some (1, 5, 11)) (some (1, 5, 11)) (.next ([-1530000000000], [1845000000000]) (some (1, 5, 11))
    (some (1, 5, 11)) (.next ([-4905000000000], [5805000000000]) (some (1, 5, 11)) (some (1, 5, 11))
    (.next ([-5220000000000], [6120000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-5280000000000], [6045000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-5595000000000], [6360000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-6030000000000], [6525000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-5430000000000], [5805000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-5745000000000], [6120000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-6405000000000], [6765000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-6345000000000], [6525000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.next
    ([-6720000000000], [6765000000000]) (some (1, 5, 11)) (some (1, 5, 11)) (.terminal (some (1, 5,
    11)) (some (1, 5, 11)) (some (1, 5, 11)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan30Owner0Part1 : FanWitness := (.next ([495000000000], [6030000000000]) (some (11, 4, 5))
    (some (11, 4, 5)) (.next ([375000000000], [5430000000000]) (some (11, 4, 5)) (some (11, 4, 5))
    (.next ([375000000000], [5745000000000]) (some (11, 4, 5)) (some (11, 4, 6)) (.next
    ([360000000000], [6405000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next ([180000000000],
    [6345000000000]) (some (11, 4, 6)) (some (11, 4, 6)) (.next ([45000000000], [6720000000000])
    (some (11, 4, 6)) (some (11, 4, 6)) (.next ([0], [1845000000000]) (some (11, 4, 6)) (some (11,
    4, 6)) (.next ([-30000000000], [6555000000000]) (some (11, 4, 6)) (some (11, 4, 7)) (.next
    ([-225000000000], [8010000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-360000000000],
    [8385000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-345000000000], [6870000000000])
    (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-750000000000], [8535000000000]) (some (11, 4, 7))
    (some (11, 4, 7)) (.next ([-630000000000], [6750000000000]) (some (11, 4, 7)) (some (11, 4, 7))
    (.next ([-765000000000], [7125000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next
    ([-945000000000], [6750000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-1080000000000],
    [7125000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-1155000000000], [7275000000000])
    (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-315000000000], [1845000000000]) (some (11, 4, 7))
    (some (11, 4, 7)) (.next ([-1470000000000], [7275000000000]) (some (11, 4, 7)) (some (11, 4, 7))
    (.next ([-1350000000000], [6345000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next
    ([-1485000000000], [6720000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next
    ([-1350000000000], [6030000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next
    ([-1485000000000], [6405000000000]) (some (11, 4, 7)) (some (11, 4, 7)) (.next ([-405000000000],
    [1665000000000]) (some (11, 4, 7)) (some (11, 4, 7)) fan30Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan30Owner0Part2 : FanWitness := (.next ([5805000000000], [1470000000000]) (some (11, 2, 5))
    (some (11, 2, 5)) (.next ([4995000000000], [1350000000000]) (some (11, 2, 5)) (some (11, 2, 5))
    (.next ([5235000000000], [1485000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
    ([4680000000000], [1350000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([4920000000000],
    [1485000000000]) (some (11, 2, 5)) (some (11, 3, 5)) (.next ([1260000000000], [405000000000])
    (some (11, 3, 5)) (some (11, 3, 5)) (.next ([4995000000000], [1875000000000]) (some (11, 3, 5))
    (some (11, 3, 5)) (.next ([4680000000000], [1875000000000]) (some (11, 3, 5)) (some (11, 3, 5))
    (.next ([1440000000000], [810000000000]) (some (11, 3, 5)) (some (11, 3, 5)) (.next
    ([1980000000000], [1125000000000]) (some (11, 3, 5)) (some (11, 4, 5)) (.next ([1260000000000],
    [720000000000]) (some (11, 4, 5)) (some (11, 4, 5)) (.next ([1665000000000], [1125000000000])
    (some (11, 4, 5)) (some (11, 4, 5)) (.next ([405000000000], [405000000000]) (some (11, 4, 5))
    (some (11, 4, 5)) (.next ([1125000000000], [1665000000000]) (some (11, 4, 5)) (some (11, 4, 5))
    (.next ([150000000000], [240000000000]) (some (11, 4, 5)) (some (11, 4, 5)) (.next
    ([720000000000], [1260000000000]) (some (11, 4, 5)) (some (11, 4, 5)) (.next ([1125000000000],
    [1980000000000]) (some (11, 4, 5)) (some (11, 4, 5)) (.next ([405000000000], [720000000000])
    (some (11, 4, 5)) (some (11, 4, 5)) (.next ([405000000000], [1260000000000]) (some (11, 4, 5))
    (some (11, 4, 5)) (.next ([315000000000], [1530000000000]) (some (11, 4, 5)) (some (11, 4, 5))
    (.next ([900000000000], [4905000000000]) (some (11, 4, 5)) (some (11, 4, 5)) (.next
    ([900000000000], [5220000000000]) (some (11, 4, 5)) (some (11, 4, 5)) (.next ([765000000000],
    [5280000000000]) (some (11, 4, 5)) (some (11, 4, 5)) (.next ([765000000000], [5595000000000])
    (some (11, 4, 5)) (some (11, 4, 5)) fan30Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan30Owner4Part0 : FanWitness := (.next ([6615000000000], [2385000000000]) (some (4, 1, 5))
    (some (4, 1, 5)) (.next ([2880000000000, 9000000000000], [1995000000000, -9000000000000]) (some
    (4, 1, 5)) (some (4, 1, 5)) (.next ([2355000000000, 9000000000000], [2520000000000,
    -9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1740000000000], [2580000000000])
    (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1740000000000], [3105000000000]) (some (4, 1, 5))
    (some (4, 1, 5)) (.next ([2160000000000, 9000000000000], [4215000000000]) (some (4, 1, 5)) (some
    (4, 1, 5)) (.next ([2400000000000], [6600000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next
    ([660000000000], [3495000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([720000000000],
    [4155000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([660000000000], [4020000000000])
    (some (4, 1, 5)) (some (4, 1, 5)) (.next ([195000000000], [4680000000000]) (some (4, 1, 5))
    (some (4, 1, 5)) (.next ([0], [4215000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next
    ([-225000000000, 9000000000000], [6840000000000, -9000000000000]) (some (0, 1, 5)) (some (0, 1,
    5)) (.next ([-2385000000000], [9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-1995000000000, 9000000000000], [4875000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-2520000000000, 9000000000000], [4875000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
    ([-2580000000000], [4320000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3105000000000],
    [4845000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-4215000000000], [6375000000000,
    9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-6600000000000], [9000000000000])
    (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3495000000000], [4155000000000]) (some (0, 1, 5))
    (some (0, 5, 5)) (.next ([-4155000000000], [4875000000000]) (some (0, 5, 5)) (some (0, 5, 5))
    (.next ([-4020000000000], [4680000000000]) (some (0, 5, 5)) (some (0, 5, 5)) (.next
    ([-4680000000000], [4875000000000]) (some (0, 5, 5)) (some (0, 5, 5)) (.terminal (some (0, 5,
    5)) (some (0, 5, 5)) (some (0, 5, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan31Owner3Part0 : FanWitness := (.next ([2370000000000], [2475000000000]) (some (6, 2, 3))
    (some (6, 2, 3)) (.next ([2160000000000, 9000000000000], [2760000000000]) (some (6, 2, 3)) (some
    (6, 2, 3)) (.next ([1005000000000], [1755000000000]) (some (6, 2, 3)) (some (6, 2, 3)) (.next
    ([2160000000000, 9000000000000], [4455000000000, -9000000000000]) (some (6, 2, 3)) (some (6, 2,
    3)) (.next ([1935000000000], [4125000000000]) (some (6, 2, 3)) (some (6, 2, 4)) (.next
    ([1770000000000], [4125000000000]) (some (6, 2, 4)) (some (6, 2, 4)) (.next ([1605000000000,
    9000000000000], [4680000000000]) (some (6, 2, 4)) (some (6, 3, 4)) (.next ([1440000000000,
    9000000000000], [4845000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([0], [2760000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-555000000000], [4680000000000]) (some (6, 3, 4))
    (some (6, 3, 4)) (.next ([-720000000000], [4845000000000]) (some (6, 3, 4)) (some (6, 3, 4))
    (.next ([-1755000000000], [8370000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next
    ([-555000000000], [1920000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-720000000000],
    [2085000000000]) (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2760000000000], [6615000000000])
    (some (6, 3, 4)) (some (6, 3, 4)) (.next ([-2310000000000], [4680000000000]) (some (6, 3, 4))
    (some (6, 3, 4)) (.next ([-2475000000000], [4845000000000]) (some (1, 3, 4)) (some (1, 3, 4))
    (.next ([-2760000000000, 0], [4920000000000, 9000000000000]) (some (1, 3, 4)) (some (1, 3, 4))
    (.next ([-1755000000000], [2760000000000]) (some (1, 3, 4)) (some (1, 3, 4)) (.next
    ([-4455000000000, 9000000000000], [6615000000000]) (some (1, 3, 4)) (some (1, 3, 4)) (.next
    ([-4125000000000], [6060000000000]) (some (1, 3, 4)) (some (1, 3, 4)) (.next ([-4125000000000],
    [5895000000000]) (some (1, 3, 4)) (some (1, 3, 4)) (.next ([-4680000000000, 0], [6285000000000,
    9000000000000]) (some (1, 3, 4)) (some (1, 3, 4)) (.next ([-4845000000000, 0], [6285000000000,
    9000000000000]) (some (1, 3, 4)) (some (1, 3, 4)) (.terminal (some (1, 3, 4)) (some (1, 3, 4))
    (some (1, 3, 4)))))))))))))))))))))))))))

theorem excluded24_0 : ExcludedOn (model24.B 0 ++ [step24.q]) 9000000000000 (model24.caps 0)
    (model24.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6525000000000], [30000000000]) (some (7, 10, 4))
      (some (8, 10, 4)) (.next ([6525000000000], [345000000000]) (some (8, 10, 4)) (some (8, 10, 4))
      (.next ([6360000000000], [765000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
      ([4845000000000], [600000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([6045000000000],
      [1080000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([6120000000000], [1155000000000])
      (some (8, 10, 4)) (some (8, 10, 4)) (.next ([3000000000000], [600000000000]) (some (8, 10, 4))
      (some (8, 10, 4)) (.next ([4530000000000], [915000000000]) (some (8, 10, 4)) (some (8, 10, 4))
      (.next ([1530000000000], [315000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
      ([5805000000000], [1470000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
      ([5235000000000], [1485000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
      ([4920000000000], [1485000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next
      ([3000000000000], [915000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([3720000000000],
      [1320000000000]) (some (8, 10, 4)) (some (8, 10, 4)) (.next ([4995000000000], [1875000000000])
      (some (8, 10, 4)) (some (8, 10, 4)) (.next ([3405000000000], [1320000000000]) (some (8, 10,
      4)) (some (8, 10, 4)) (.next ([4680000000000], [1875000000000]) (some (8, 10, 4)) (some (10,
      10, 4)) fan24Owner0Part1)))))))))))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded24_1 : ExcludedOn (model24.B 1 ++ [step24.q]) 9000000000000 (model24.caps 1)
    (model24.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_2 : ExcludedOn (model24.B 2 ++ [step24.q]) 9000000000000 (model24.caps 2)
    (model24.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_3 : ExcludedOn (model24.B 3 ++ [step24.q]) 9000000000000 (model24.caps 3)
    (model24.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3405000000000], [87000000000]) (some (4, 6, 6))
      (some (5, 6, 6)) (.next ([3852000000000], [555000000000]) (some (5, 6, 6)) (some (5, 6, 6))
      (.next ([3930000000000], [750000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next
      ([3960000000000], [915000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([6480000000000,
      9000000000000], [2715000000000, -9000000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next
      ([1770000000000, -9000000000000], [750000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next
      ([1800000000000, -9000000000000], [915000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next
      ([2628000000000, -9000000000000], [1692000000000, 9000000000000]) (some (5, 6, 3)) (some (5,
      6, 3)) (.next ([2628000000000, 9000000000000], [2160000000000, -9000000000000]) (some (5, 6,
      3)) (some (5, 6, 3)) (.next ([2160000000000, 9000000000000], [2160000000000, 9000000000000])
      (some (5, 6, 3)) (some (5, 6, 4)) (.next ([4320000000000], [4875000000000]) (some (5, 6, 4))
      (some (5, 6, 4)) (.next ([2160000000000, -9000000000000], [4875000000000]) (some (5, 6, 4))
      (some (5, 6, 4)) (.next ([1410000000000, 9000000000000], [4680000000000]) (some (5, 6, 4))
      (some (5, 6, 4)) (.next ([1245000000000, 9000000000000], [4875000000000]) (some (5, 6, 4))
      (some (5, 6, 4)) (.next ([30000000000], [165000000000]) (some (5, 6, 4)) (some (5, 6, 4))
      fan24Owner3Part0)))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded24_5 : ExcludedOn (model24.B 5 ++ [step24.q]) 9000000000000 (model24.caps 5)
    (model24.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_6 : ExcludedOn (model24.B 6 ++ [step24.q]) 9000000000000 (model24.caps 6)
    (model24.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_7 : ExcludedOn (model24.B 7 ++ [step24.q]) 9000000000000 (model24.caps 7)
    (model24.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_8 : ExcludedOn (model24.B 8 ++ [step24.q]) 9000000000000 (model24.caps 8)
    (model24.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_9 : ExcludedOn (model24.B 9 ++ [step24.q]) 9000000000000 (model24.caps 9)
    (model24.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked24 : StepValid model24 9000000000000 step24 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded24_0
    · exact excluded24_1
    · exact excluded24_2
    · exact excluded24_3
    · exact (hj rfl).elim
    · exact excluded24_5
    · exact excluded24_6
    · exact excluded24_7
    · exact excluded24_8
    · exact excluded24_9
theorem next24 : model24.insert step24 = model25 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded25_0 : ExcludedOn (model25.B 0 ++ [step25.q]) 9000000000000 (model25.caps 0)
    (model25.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_1 : ExcludedOn (model25.B 1 ++ [step25.q]) 9000000000000 (model25.caps 1)
    (model25.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_3 : ExcludedOn (model25.B 3 ++ [step25.q]) 9000000000000 (model25.caps 3)
    (model25.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3405000000000], [87000000000]) (some (4, 2, 6))
      (some (5, 2, 6)) (.next ([3930000000000], [750000000000]) (some (5, 2, 6)) (some (5, 2, 6))
      (.next ([3960000000000], [915000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
      ([5190000000000], [2160000000000, 9000000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
      ([1770000000000, -9000000000000], [750000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
      ([1800000000000, -9000000000000], [915000000000]) (some (5, 2, 6)) (some (5, 2, 6)) (.next
      ([2628000000000, -9000000000000], [1692000000000, 9000000000000]) (some (5, 2, 6)) (some (5,
      2, 6)) (.next ([2628000000000, 9000000000000], [2160000000000, -9000000000000]) (some (5, 2,
      6)) (some (5, 2, 6)) (.next ([2160000000000, 9000000000000], [2160000000000, 9000000000000])
      (some (5, 2, 6)) (some (5, 2, 6)) (.next ([4440000000000], [4680000000000]) (some (5, 2, 6))
      (some (5, 2, 6)) (.next ([4275000000000], [4875000000000]) (some (5, 2, 6)) (some (5, 2, 6))
      fan25Owner3Part0)))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded25_4 : ExcludedOn (model25.B 4 ++ [step25.q]) 9000000000000 (model25.caps 4)
    (model25.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_5 : ExcludedOn (model25.B 5 ++ [step25.q]) 9000000000000 (model25.caps 5)
    (model25.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_6 : ExcludedOn (model25.B 6 ++ [step25.q]) 9000000000000 (model25.caps 6)
    (model25.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_7 : ExcludedOn (model25.B 7 ++ [step25.q]) 9000000000000 (model25.caps 7)
    (model25.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_8 : ExcludedOn (model25.B 8 ++ [step25.q]) 9000000000000 (model25.caps 8)
    (model25.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_9 : ExcludedOn (model25.B 9 ++ [step25.q]) 9000000000000 (model25.caps 9)
    (model25.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked25 : StepValid model25 9000000000000 step25 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded25_0
    · exact excluded25_1
    · exact (hj rfl).elim
    · exact excluded25_3
    · exact excluded25_4
    · exact excluded25_5
    · exact excluded25_6
    · exact excluded25_7
    · exact excluded25_8
    · exact excluded25_9
theorem next25 : model25.insert step25 = model26 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded26_1 : ExcludedOn (model26.B 1 ++ [step26.q]) 9000000000000 (model26.caps 1)
    (model26.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3375000000000], [3240000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([2160000000000, 9000000000000], [2160000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([3375000000000], [5400000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([1215000000000, -9000000000000], [7560000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [2160000000000, 9000000000000]) none
      none (.next ([-3240000000000, 9000000000000], [6615000000000, -9000000000000]) none none
      (.next ([-2160000000000, -9000000000000], [4320000000000, 18000000000000]) (some (3, 1, 0))
      (some (3, 1, 0)) (.next ([-5400000000000], [8775000000000]) (some (3, 1, 0)) (some (3, 1, 0))
      (.next ([-7560000000000, -9000000000000], [8775000000000, 0]) (some (3, 1, 0)) (some (3, 1,
      0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded26_2 : ExcludedOn (model26.B 2 ++ [step26.q]) 9000000000000 (model26.caps 2)
    (model26.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_3 : ExcludedOn (model26.B 3 ++ [step26.q]) 9000000000000 (model26.caps 3)
    (model26.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_4 : ExcludedOn (model26.B 4 ++ [step26.q]) 9000000000000 (model26.caps 4)
    (model26.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_5 : ExcludedOn (model26.B 5 ++ [step26.q]) 9000000000000 (model26.caps 5)
    (model26.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5025000000000], [375000000000]) (some (5, 0, 5))
      (some (5, 1, 5)) fan26Owner5Part0)) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0
      1 100
      (by decide +kernel)
  certify_fan

theorem excluded26_6 : ExcludedOn (model26.B 6 ++ [step26.q]) 9000000000000 (model26.caps 6)
    (model26.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2385000000000, 9000000000000], [1215000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([3375000000000], [3240000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([2160000000000, 9000000000000],
      [6840000000000, -9000000000000]) (some (2, 0, 2)) (some (3, 0, 2)) (.next ([225000000000],
      [3375000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [2160000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-1215000000000, 9000000000000],
      [3600000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-3240000000000, 9000000000000],
      [6615000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-6840000000000,
      9000000000000], [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([-3375000000000], [3600000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1,
      2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded26_7 : ExcludedOn (model26.B 7 ++ [step26.q]) 9000000000000 (model26.caps 7)
    (model26.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_8 : ExcludedOn (model26.B 8 ++ [step26.q]) 9000000000000 (model26.caps 8)
    (model26.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_9 : ExcludedOn (model26.B 9 ++ [step26.q]) 9000000000000 (model26.caps 9)
    (model26.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked26 : StepValid model26 9000000000000 step26 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded26_1
    · exact excluded26_2
    · exact excluded26_3
    · exact excluded26_4
    · exact excluded26_5
    · exact excluded26_6
    · exact excluded26_7
    · exact excluded26_8
    · exact excluded26_9
theorem next26 : model26.insert step26 = model27 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded27_0 : ExcludedOn (model27.B 0 ++ [step27.q]) 9000000000000 (model27.caps 0)
    (model27.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_1 : ExcludedOn (model27.B 1 ++ [step27.q]) 9000000000000 (model27.caps 1)
    (model27.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_2 : ExcludedOn (model27.B 2 ++ [step27.q]) 9000000000000 (model27.caps 2)
    (model27.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_4 : ExcludedOn (model27.B 4 ++ [step27.q]) 9000000000000 (model27.caps 4)
    (model27.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_5 : ExcludedOn (model27.B 5 ++ [step27.q]) 9000000000000 (model27.caps 5)
    (model27.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_6 : ExcludedOn (model27.B 6 ++ [step27.q]) 9000000000000 (model27.caps 6)
    (model27.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_7 : ExcludedOn (model27.B 7 ++ [step27.q]) 9000000000000 (model27.caps 7)
    (model27.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_8 : ExcludedOn (model27.B 8 ++ [step27.q]) 9000000000000 (model27.caps 8)
    (model27.ord 8) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1500000000000], [90000000000]) (some (0, 0, 4))
      (some (0, 1, 4)) (.next ([4320000000000], [420000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([4185000000000], [585000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([2685000000000], [495000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([3180000000000],
      [1500000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([4230000000000], [2010000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2760000000000], [2055000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([2760000000000], [6240000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([0], [4770000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-90000000000],
      [1590000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-420000000000], [4740000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-585000000000], [4770000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([-495000000000], [3180000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([-1500000000000], [4680000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-2010000000000], [6240000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-2055000000000], [4815000000000]) (some (0, 1, 4)) (some (0, 4, 4)) (.next
      ([-6240000000000], [9000000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.terminal (some (0, 4,
      3)) (some (0, 4, 0)) (some (0, 4, 3))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded27_9 : ExcludedOn (model27.B 9 ++ [step27.q]) 9000000000000 (model27.caps 9)
    (model27.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked27 : StepValid model27 9000000000000 step27 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded27_0
    · exact excluded27_1
    · exact excluded27_2
    · exact (hj rfl).elim
    · exact excluded27_4
    · exact excluded27_5
    · exact excluded27_6
    · exact excluded27_7
    · exact excluded27_8
    · exact excluded27_9
theorem next27 : model27.insert step27 = model28 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded28_0 : ExcludedOn (model28.B 0 ++ [step28.q]) 9000000000000 (model28.caps 0)
    (model28.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_1 : ExcludedOn (model28.B 1 ++ [step28.q]) 9000000000000 (model28.caps 1)
    (model28.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_2 : ExcludedOn (model28.B 2 ++ [step28.q]) 9000000000000 (model28.caps 2)
    (model28.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_4 : ExcludedOn (model28.B 4 ++ [step28.q]) 9000000000000 (model28.caps 4)
    (model28.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2880000000000, 9000000000000], [1995000000000,
      -9000000000000]) (some (5, 0, 2)) (some (5, 1, 3)) fan28Owner4Part0)) (den := 9000000000000)
      (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded28_5 : ExcludedOn (model28.B 5 ++ [step28.q]) 9000000000000 (model28.caps 5)
    (model28.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_6 : ExcludedOn (model28.B 6 ++ [step28.q]) 9000000000000 (model28.caps 6)
    (model28.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_7 : ExcludedOn (model28.B 7 ++ [step28.q]) 9000000000000 (model28.caps 7)
    (model28.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_8 : ExcludedOn (model28.B 8 ++ [step28.q]) 9000000000000 (model28.caps 8)
    (model28.ord 8) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4785000000000], [90000000000]) (some (0, 0, 4))
      (some (0, 1, 4)) (.next ([1500000000000], [90000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([4185000000000], [585000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([4680000000000], [690000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([2685000000000],
      [495000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([3180000000000], [1500000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([4680000000000], [4875000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([1500000000000], [3375000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([0], [4770000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-90000000000],
      [4875000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-90000000000], [1590000000000])
      (some (0, 1, 4)) (some (0, 4, 4)) (.next ([-585000000000], [4770000000000]) (some (0, 4, 4))
      (some (0, 4, 4)) (.next ([-690000000000], [5370000000000]) (some (0, 4, 4)) (some (0, 4, 4))
      (.next ([-495000000000], [3180000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-1500000000000], [4680000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-4875000000000], [9555000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-3375000000000], [4875000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.terminal (some (0, 4,
      3)) (some (0, 4, 0)) (some (0, 4, 3))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded28_9 : ExcludedOn (model28.B 9 ++ [step28.q]) 9000000000000 (model28.caps 9)
    (model28.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked28 : StepValid model28 9000000000000 step28 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded28_0
    · exact excluded28_1
    · exact excluded28_2
    · exact (hj rfl).elim
    · exact excluded28_4
    · exact excluded28_5
    · exact excluded28_6
    · exact excluded28_7
    · exact excluded28_8
    · exact excluded28_9
theorem next28 : model28.insert step28 = model29 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded29_0 : ExcludedOn (model29.B 0 ++ [step29.q]) 9000000000000 (model29.caps 0)
    (model29.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_1 : ExcludedOn (model29.B 1 ++ [step29.q]) 9000000000000 (model29.caps 1)
    (model29.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_2 : ExcludedOn (model29.B 2 ++ [step29.q]) 9000000000000 (model29.caps 2)
    (model29.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_4 : ExcludedOn (model29.B 4 ++ [step29.q]) 9000000000000 (model29.caps 4)
    (model29.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2880000000000, 9000000000000], [1995000000000,
      -9000000000000]) (some (5, 0, 2)) (some (5, 1, 3)) (.next ([4875000000000], [3495000000000])
      (some (5, 1, 3)) (some (5, 1, 3)) (.next ([2355000000000, 9000000000000], [2520000000000,
      -9000000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([2160000000000, 9000000000000],
      [4215000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([720000000000], [1995000000000,
      -9000000000000]) (some (5, 1, 3)) (some (5, 1, 3)) (.next ([660000000000], [3495000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.next ([720000000000], [4155000000000]) (some (4, 1, 3))
      (some (4, 1, 3)) (.next ([660000000000], [4020000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([195000000000], [4155000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([195000000000], [4680000000000]) (some (4, 1, 3)) (some (4, 1, 5)) (.next ([0],
      [4215000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([-1995000000000, 9000000000000],
      [4875000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3495000000000], [8370000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-2520000000000, 9000000000000], [4875000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-4215000000000], [6375000000000, 9000000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-1995000000000, 9000000000000], [2715000000000,
      -9000000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-3495000000000], [4155000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-4155000000000], [4875000000000]) (some (0, 1, 5))
      (some (0, 2, 5)) (.next ([-4020000000000], [4680000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-4155000000000], [4350000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-4680000000000], [4875000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2,
      5)) (some (0, 2, 5)) (some (0, 2, 5))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded29_5 : ExcludedOn (model29.B 5 ++ [step29.q]) 9000000000000 (model29.caps 5)
    (model29.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_6 : ExcludedOn (model29.B 6 ++ [step29.q]) 9000000000000 (model29.caps 6)
    (model29.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_7 : ExcludedOn (model29.B 7 ++ [step29.q]) 9000000000000 (model29.caps 7)
    (model29.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_8 : ExcludedOn (model29.B 8 ++ [step29.q]) 9000000000000 (model29.caps 8)
    (model29.ord 8) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([1500000000000], [90000000000]) (some (0, 0, 4))
      (some (0, 1, 4)) (.next ([4185000000000], [585000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([4845000000000], [690000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([2685000000000], [495000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([3180000000000],
      [1500000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([4845000000000], [4875000000000])
      (some (0, 1, 4)) (some (0, 1, 4)) (.next ([1665000000000], [3375000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([75000000000], [4875000000000]) (some (0, 1, 4)) (some (0, 1, 4))
      (.next ([0], [4770000000000]) (some (0, 1, 4)) (some (0, 4, 4)) (.next ([-90000000000],
      [1590000000000]) (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-585000000000], [4770000000000])
      (some (0, 4, 4)) (some (0, 4, 4)) (.next ([-690000000000], [5535000000000]) (some (0, 4, 4))
      (some (0, 4, 4)) (.next ([-495000000000], [3180000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([-1500000000000], [4680000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-4875000000000], [9720000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-3375000000000], [5040000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next
      ([-4875000000000], [4950000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.terminal (some (0, 4,
      3)) (some (0, 4, 0)) (some (0, 4, 3))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded29_9 : ExcludedOn (model29.B 9 ++ [step29.q]) 9000000000000 (model29.caps 9)
    (model29.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked29 : StepValid model29 9000000000000 step29 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded29_0
    · exact excluded29_1
    · exact excluded29_2
    · exact (hj rfl).elim
    · exact excluded29_4
    · exact excluded29_5
    · exact excluded29_6
    · exact excluded29_7
    · exact excluded29_8
    · exact excluded29_9
theorem next29 : model29.insert step29 = model30 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded30_0 : ExcludedOn (model30.B 0 ++ [step30.q]) 9000000000000 (model30.caps 0)
    (model30.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6525000000000], [30000000000]) (some (11, 1, 5))
      (some (11, 2, 5)) (.next ([7785000000000], [225000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([8025000000000], [360000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6525000000000], [345000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([7785000000000],
      [750000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6120000000000], [630000000000])
      (some (11, 2, 5)) (some (11, 2, 5)) (.next ([6360000000000], [765000000000]) (some (11, 2, 5))
      (some (11, 2, 5)) (.next ([5805000000000], [945000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      (.next ([6045000000000], [1080000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([6120000000000], [1155000000000]) (some (11, 2, 5)) (some (11, 2, 5)) (.next
      ([1530000000000], [315000000000]) (some (11, 2, 5)) (some (11, 2, 5))
      fan30Owner0Part2)))))))))))) (den
      := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded30_1 : ExcludedOn (model30.B 1 ++ [step30.q]) 9000000000000 (model30.caps 1)
    (model30.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_2 : ExcludedOn (model30.B 2 ++ [step30.q]) 9000000000000 (model30.caps 2)
    (model30.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5190000000000], [1425000000000]) (some (0, 3,
      1)) (some (0, 3, 1)) (.next ([4545000000000, 9000000000000], [4455000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2160000000000, 9000000000000], [3810000000000, 0])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([2385000000000], [6615000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([0], [3810000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-1425000000000], [6615000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([-4455000000000,
      9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-3810000000000,
      0], [5970000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-6615000000000], [9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded30_4 : ExcludedOn (model30.B 4 ++ [step30.q]) 9000000000000 (model30.caps 4)
    (model30.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6615000000000], [225000000000, -9000000000000])
      (some (5, 0, 5)) (some (5, 1, 5)) fan30Owner4Part0)) (den := 9000000000000) (fuel
      := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded30_5 : ExcludedOn (model30.B 5 ++ [step30.q]) 9000000000000 (model30.caps 5)
    (model30.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_6 : ExcludedOn (model30.B 6 ++ [step30.q]) 9000000000000 (model30.caps 6)
    (model30.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_7 : ExcludedOn (model30.B 7 ++ [step30.q]) 9000000000000 (model30.caps 7)
    (model30.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_8 : ExcludedOn (model30.B 8 ++ [step30.q]) 9000000000000 (model30.caps 8)
    (model30.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_9 : ExcludedOn (model30.B 9 ++ [step30.q]) 9000000000000 (model30.caps 9)
    (model30.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked30 : StepValid model30 9000000000000 step30 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded30_0
    · exact excluded30_1
    · exact excluded30_2
    · exact (hj rfl).elim
    · exact excluded30_4
    · exact excluded30_5
    · exact excluded30_6
    · exact excluded30_7
    · exact excluded30_8
    · exact excluded30_9
theorem next30 : model30.insert step30 = model31 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

theorem excluded31_0 : ExcludedOn (model31.B 0 ++ [step31.q]) 9000000000000 (model31.caps 0)
    (model31.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_1 : ExcludedOn (model31.B 1 ++ [step31.q]) 9000000000000 (model31.caps 1)
    (model31.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_2 : ExcludedOn (model31.B 2 ++ [step31.q]) 9000000000000 (model31.caps 2)
    (model31.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_3 : ExcludedOn (model31.B 3 ++ [step31.q]) 9000000000000 (model31.caps 3)
    (model31.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4125000000000], [555000000000]) (some (4, 1, 3))
      (some (6, 2, 3)) (.next ([4125000000000], [720000000000]) (some (6, 2, 3)) (some (6, 2, 3))
      (.next ([6615000000000], [1755000000000]) (some (6, 2, 3)) (some (6, 2, 3)) (.next
      ([1365000000000], [555000000000]) (some (6, 2, 3)) (some (6, 2, 3)) (.next ([1365000000000],
      [720000000000]) (some (6, 2, 3)) (some (6, 2, 3)) (.next ([3855000000000], [2760000000000])
      (some (6, 2, 3)) (some (6, 2, 3)) (.next ([2370000000000], [2310000000000]) (some (6, 2, 3))
      (some (6, 2, 3)) fan31Owner3Part0)))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded31_4 : ExcludedOn (model31.B 4 ++ [step31.q]) 9000000000000 (model31.caps 4)
    (model31.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_5 : ExcludedOn (model31.B 5 ++ [step31.q]) 9000000000000 (model31.caps 5)
    (model31.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_6 : ExcludedOn (model31.B 6 ++ [step31.q]) 9000000000000 (model31.caps 6)
    (model31.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_7 : ExcludedOn (model31.B 7 ++ [step31.q]) 9000000000000 (model31.caps 7)
    (model31.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_9 : ExcludedOn (model31.B 9 ++ [step31.q]) 9000000000000 (model31.caps 9)
    (model31.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked31 : StepValid model31 9000000000000 step31 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded31_0
    · exact excluded31_1
    · exact excluded31_2
    · exact excluded31_3
    · exact excluded31_4
    · exact excluded31_5
    · exact excluded31_6
    · exact excluded31_7
    · exact (hj rfl).elim
    · exact excluded31_9
theorem next31 : model31.insert step31 = model32 := by
  apply Model.ext_checkpoint_field_checks
  all_goals
    repeat' apply And.intro
    all_goals
      change _ = _
      as_aux_lemma => rfl

end Sext240000250000
end ConwaySoifer.Simplified.Certificates
