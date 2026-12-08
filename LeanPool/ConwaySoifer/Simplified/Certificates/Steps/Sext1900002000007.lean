/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs
import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext190000200000

/-!
# Sext 190000 200000 7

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext190000200000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext190000200000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan57Owner3Part0 : FanWitness := (.next ([1290000000000], [1710000000000]) (some (5, 0, 6))
    (some (5, 0, 6)) (.next ([3000000000000], [4632000000000]) (some (5, 0, 6)) (some (5, 0, 6))
    (.next ([2130000000000, 9000000000000], [3870000000000, -9000000000000]) (some (5, 0, 6)) (some
    (5, 0, 6)) (.next ([3000000000000], [5922000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next
    ([1710000000000, 9000000000000], [5922000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next
    ([750000000000], [5145000000000]) (some (5, 0, 6)) (some (5, 1, 6)) (.next ([750000000000],
    [6435000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([420000000000], [5580000000000])
    (some (5, 1, 6)) (some (5, 1, 6)) (.next ([0, 9000000000000], [1290000000000, -9000000000000])
    (some (5, 1, 6)) (some (5, 1, 6)) (.next ([0], [5922000000000]) (some (5, 1, 6)) (some (5, 1,
    6)) (.next ([-540000000000, 9000000000000], [6435000000000]) (some (0, 1, 6)) (some (0, 1, 6))
    (.next ([-435000000000], [3765000000000]) (some (0, 1, 6)) (some (0, 1, 6)) (.next
    ([-2250000000000], [6435000000000]) (some (0, 1, 6)) (some (0, 2, 6)) (.next ([-2580000000000],
    [6000000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-2580000000000], [4710000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1710000000000], [3000000000000]) (some (0, 2, 6))
    (some (0, 2, 6)) (.next ([-4632000000000], [7632000000000]) (some (0, 2, 6)) (some (0, 2, 6))
    (.next ([-3870000000000, 9000000000000], [6000000000000]) (some (0, 2, 6)) (some (0, 2, 6))
    (.next ([-5922000000000], [8922000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next
    ([-5922000000000, 0], [7632000000000, 9000000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next
    ([-5145000000000], [5895000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-6435000000000],
    [7185000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-5580000000000], [6000000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1290000000000, 9000000000000], [1290000000000])
    (some (0, 2, 6)) (some (0, 2, 6)) (.terminal (some (0, 2, 6)) (some (0, 2, 4)) (some (0, 2,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan58Owner3Part0 : FanWitness := (.next ([3000000000000], [4632000000000]) (some (5, 6, 3))
    (some (5, 6, 3)) (.next ([2130000000000, 9000000000000], [3870000000000, -9000000000000]) (some
    (5, 6, 3)) (some (5, 6, 3)) (.next ([1710000000000, 9000000000000], [5922000000000]) (some (5,
    6, 3)) (some (5, 6, 3)) (.next ([750000000000], [5145000000000]) (some (5, 6, 3)) (some (5, 6,
    3)) (.next ([420000000000], [5580000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([0,
    9000000000000], [1290000000000, -9000000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([0],
    [5922000000000]) (some (5, 6, 3)) (some (5, 6, 4)) (.next ([-165000000000], [6000000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-60000000000], [915000000000]) (some (0, 6, 4)) (some
    (0, 6, 4)) (.next ([-540000000000, 9000000000000], [6435000000000]) (some (0, 6, 4)) (some (0,
    6, 4)) (.next ([-435000000000], [3765000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-1455000000000, 9000000000000], [7290000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-1290000000000], [3705000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2250000000000],
    [6435000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3165000000000], [7290000000000])
    (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2580000000000], [4710000000000]) (some (0, 2, 4))
    (some (0, 2, 4)) (.next ([-1797000000000], [3165000000000]) (some (0, 2, 4)) (some (0, 2, 4))
    (.next ([-1710000000000], [3000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
    ([-4632000000000], [7632000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3870000000000,
    9000000000000], [6000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-5922000000000, 0],
    [7632000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-5145000000000],
    [5895000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-5580000000000], [6000000000000])
    (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1290000000000, 9000000000000], [1290000000000])
    (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2,
    4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan59Owner3Part0 : FanWitness := (.next ([2790000000000, 9000000000000], [6210000000000,
    -9000000000000]) (some (5, 6, 6)) (some (5, 6, 3)) (.next ([1710000000000, 9000000000000],
    [5922000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([660000000000], [2340000000000])
    (some (5, 6, 3)) (some (5, 6, 3)) (.next ([750000000000], [5145000000000]) (some (5, 6, 3))
    (some (5, 6, 3)) (.next ([1080000000000], [7920000000000]) (some (5, 6, 3)) (some (5, 6, 3))
    (.next ([420000000000], [5580000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([0,
    9000000000000], [1290000000000, -9000000000000]) (some (5, 6, 3)) (some (5, 6, 3)) (.next ([0],
    [5922000000000]) (some (5, 6, 3)) (some (5, 6, 4)) (.next ([-540000000000, 9000000000000],
    [6435000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-435000000000], [3765000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2250000000000], [6435000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-3105000000000], [5670000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-2580000000000], [4710000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-1710000000000], [3000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-4632000000000],
    [7632000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-4842000000000], [7920000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-3870000000000, 9000000000000], [6000000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-6210000000000, 9000000000000], [9000000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-5922000000000, 0], [7632000000000, 9000000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2340000000000], [3000000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-5145000000000], [5895000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-7920000000000], [9000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-5580000000000], [6000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-1290000000000,
    9000000000000], [1290000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.terminal (some (0, 6, 4))
    (some (0, 6, 4)) (some (0, 6, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan60Owner0Part0 : FanWitness := (.next ([-465000000000], [750000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-2085000000000], [3270000000000]) (some (0, 3, 10)) (some (0, 4, 10))
    (.next ([-3735000000000], [5820000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-945000000000], [1455000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4290000000000],
    [6570000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4485000000000], [6570000000000])
    (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-3930000000000], [5640000000000]) (some (0, 4, 10))
    (some (0, 4, 10)) (.next ([-765000000000], [1080000000000]) (some (0, 4, 10)) (some (0, 4, 10))
    (.next ([-7005000000000], [9630000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-4680000000000], [6390000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-4110000000000], [5445000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-4860000000000], [6195000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-7290000000000], [9165000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-2835000000000], [3555000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-570000000000],
    [705000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-2085000000000], [2520000000000])
    (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-945000000000], [1140000000000]) (some (0, 4, 10))
    (some (0, 4, 10)) (.next ([-4245000000000], [4875000000000]) (some (0, 4, 10)) (some (0, 4, 10))
    (.next ([-3570000000000], [4080000000000]) (some (0, 4, 10)) (some (1, 4, 10)) (.next
    ([-4995000000000], [5625000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-3000000000000], [3375000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-6060000000000], [6630000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-2805000000000], [3000000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.next
    ([-6810000000000], [7005000000000]) (some (1, 4, 10)) (some (1, 4, 10)) (.terminal (some (1, 4,
    10)) (some (1, 4, 10)) (some (1, 4, 10)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan60Owner0Part1 : FanWitness := (.next ([-180000000000], [6345000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-375000000000], [7200000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-195000000000], [2625000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-555000000000], [7095000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-750000000000],
    [7380000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-750000000000], [7290000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-1125000000000], [7485000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-1455000000000], [7515000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-1500000000000], [7665000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-570000000000], [2025000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-2205000000000],
    [7800000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-945000000000], [3000000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-180000000000], [570000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-375000000000], [945000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-3735000000000], [8445000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-180000000000], [375000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-4485000000000],
    [9195000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-375000000000], [750000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-2790000000000], [5445000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-195000000000], [375000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-3540000000000], [6195000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-945000000000], [1650000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-570000000000],
    [945000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-3540000000000], [5820000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) fan60Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan60Owner0Part2 : FanWitness := (.next ([2085000000000], [3735000000000]) (some (10, 2, 4))
    (some (10, 2, 4)) (.next ([510000000000], [945000000000]) (some (10, 2, 4)) (some (10, 2, 4))
    (.next ([2280000000000], [4290000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
    ([2085000000000], [4485000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([1710000000000],
    [3930000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([315000000000], [765000000000])
    (some (10, 2, 4)) (some (10, 2, 4)) (.next ([2625000000000], [7005000000000]) (some (10, 2, 4))
    (some (10, 2, 4)) (.next ([1710000000000], [4680000000000]) (some (10, 2, 4)) (some (10, 2, 4))
    (.next ([1335000000000], [4110000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
    ([1335000000000], [4860000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([1875000000000],
    [7290000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([720000000000], [2835000000000])
    (some (10, 2, 4)) (some (10, 2, 10)) (.next ([135000000000], [570000000000]) (some (10, 2, 10))
    (some (10, 2, 10)) (.next ([435000000000], [2085000000000]) (some (10, 2, 10)) (some (10, 2,
    10)) (.next ([195000000000], [945000000000]) (some (10, 2, 10)) (some (10, 3, 10)) (.next
    ([630000000000], [4245000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([510000000000],
    [3570000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([630000000000], [4995000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([375000000000], [3000000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([570000000000], [6060000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([195000000000], [2805000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([195000000000], [6810000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([0],
    [750000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-30000000000], [2835000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) fan60Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan60Owner0Part3 : FanWitness := (.next ([2430000000000], [195000000000]) (some (10, 2, 4))
    (some (10, 2, 4)) (.next ([6540000000000], [555000000000]) (some (10, 2, 4)) (some (10, 2, 4))
    (.next ([6630000000000], [750000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
    ([6540000000000], [750000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([6360000000000],
    [1125000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([6060000000000], [1455000000000])
    (some (10, 2, 4)) (some (10, 2, 4)) (.next ([6165000000000], [1500000000000]) (some (10, 2, 4))
    (some (10, 2, 4)) (.next ([1455000000000], [570000000000]) (some (10, 2, 4)) (some (10, 2, 4))
    (.next ([5595000000000], [2205000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
    ([2055000000000], [945000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([390000000000],
    [180000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([570000000000], [375000000000])
    (some (10, 2, 4)) (some (10, 2, 4)) (.next ([4710000000000], [3735000000000]) (some (10, 2, 4))
    (some (10, 2, 4)) (.next ([195000000000], [180000000000]) (some (10, 2, 4)) (some (10, 2, 4))
    (.next ([4710000000000], [4485000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
    ([375000000000], [375000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([2655000000000],
    [2790000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([180000000000], [195000000000])
    (some (10, 2, 4)) (some (10, 2, 4)) (.next ([2655000000000], [3540000000000]) (some (10, 2, 4))
    (some (10, 2, 4)) (.next ([705000000000], [945000000000]) (some (10, 2, 4)) (some (10, 2, 4))
    (.next ([375000000000], [570000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next
    ([2280000000000], [3540000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([285000000000],
    [465000000000]) (some (10, 2, 4)) (some (10, 2, 4)) (.next ([1185000000000], [2085000000000])
    (some (10, 2, 4)) (some (10, 2, 4)) fan60Owner0Part2))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan60Owner1Part0 : FanWitness := (.next ([1290000000000, -9000000000000], [870000000000, 0])
    (some (5, 5, 2)) (some (5, 5, 2)) (.next ([5280000000000, 9000000000000], [4290000000000,
    -9000000000000]) (some (5, 5, 2)) (some (5, 5, 2)) (.next ([2715000000000], [2625000000000])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1710000000000, 9000000000000], [1710000000000,
    9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([3570000000000], [6000000000000])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1860000000000, -9000000000000], [6000000000000, 0])
    (some (5, 1, 2)) (some (5, 1, 2)) (.next ([855000000000], [3375000000000]) (some (5, 1, 2))
    (some (5, 1, 2)) (.next ([840000000000, 9000000000000], [3870000000000]) (some (5, 1, 2)) (some
    (5, 1, 2)) (.next ([360000000000], [2145000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
    ([570000000000], [5130000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([0], [1710000000000,
    9000000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([-870000000000], [3870000000000])
    (some (5, 1, 2)) (some (5, 1, 3)) (.next ([-855000000000, -9000000000000], [3375000000000, 0])
    (some (5, 1, 3)) (some (5, 1, 3)) (.next ([-1665000000000, 9000000000000], [4230000000000])
    (some (5, 1, 3)) (some (5, 1, 3)) (.next ([-870000000000, 0], [2160000000000, -9000000000000])
    (some (5, 1, 3)) (some (5, 1, 3)) (.next ([-4290000000000, 9000000000000], [9570000000000])
    (some (5, 1, 3)) (some (5, 1, 4)) (.next ([-2625000000000], [5340000000000]) (some (5, 1, 4))
    (some (5, 1, 4)) (.next ([-1710000000000, -9000000000000], [3420000000000, 18000000000000])
    (some (5, 1, 4)) (some (5, 1, 4)) (.next ([-6000000000000], [9570000000000]) (some (5, 1, 4))
    (some (5, 1, 4)) (.next ([-6000000000000, 0], [7860000000000, -9000000000000]) (some (5, 1, 4))
    (some (5, 1, 4)) (.next ([-3375000000000], [4230000000000]) (some (5, 1, 4)) (some (5, 1, 4))
    (.next ([-3870000000000], [4710000000000, 9000000000000]) (some (5, 1, 4)) (some (5, 1, 4))
    (.next ([-2145000000000], [2505000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.next
    ([-5130000000000], [5700000000000]) (some (5, 1, 4)) (some (5, 1, 4)) (.terminal (some (5, 1,
    4)) (some (5, 1, 5)) (some (5, 1, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan60Owner3Part0 : FanWitness := (.next ([3000000000000], [4632000000000]) (some (5, 0, 6))
    (some (5, 0, 6)) (.next ([2130000000000, 9000000000000], [3870000000000, -9000000000000]) (some
    (5, 0, 6)) (some (5, 0, 6)) (.next ([1710000000000, 9000000000000], [5922000000000]) (some (5,
    0, 6)) (some (5, 0, 6)) (.next ([750000000000], [5145000000000]) (some (5, 0, 6)) (some (5, 1,
    6)) (.next ([420000000000], [5580000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([0,
    9000000000000], [1290000000000, -9000000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([0],
    [5922000000000]) (some (5, 1, 6)) (some (5, 1, 6)) (.next ([-492000000000], [8922000000000])
    (some (0, 1, 6)) (some (0, 1, 6)) (.next ([-540000000000, 9000000000000], [6435000000000]) (some
    (0, 1, 6)) (some (0, 1, 6)) (.next ([-435000000000], [3765000000000]) (some (0, 1, 6)) (some (0,
    1, 6)) (.next ([-1005000000000], [7185000000000]) (some (0, 1, 6)) (some (0, 2, 6)) (.next
    ([-570000000000], [3420000000000]) (some (0, 2, 6)) (some (0, 2, 6)) (.next ([-1290000000000,
    9000000000000], [6720000000000, -9000000000000]) (some (0, 2, 6)) (some (0, 6, 6)) (.next
    ([-1290000000000], [5430000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2250000000000],
    [6435000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-3000000000000], [8430000000000])
    (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-2580000000000], [4710000000000]) (some (0, 6, 4))
    (some (0, 6, 4)) (.next ([-1710000000000], [3000000000000]) (some (0, 6, 4)) (some (0, 6, 4))
    (.next ([-4632000000000], [7632000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-3870000000000, 9000000000000], [6000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-5922000000000, 0], [7632000000000, 9000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next
    ([-5145000000000], [5895000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-5580000000000],
    [6000000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.next ([-1290000000000, 9000000000000],
    [1290000000000]) (some (0, 6, 4)) (some (0, 6, 4)) (.terminal (some (0, 6, 4)) (some (0, 6, 4))
    (some (0, 6, 4)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan62Owner0Part0 : FanWitness := (.next ([-2085000000000], [3270000000000]) (some (0, 3, 10))
    (some (0, 4, 10)) (.next ([-3735000000000], [5820000000000]) (some (0, 4, 10)) (some (0, 4, 10))
    (.next ([-945000000000], [1455000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-4290000000000], [6570000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-4485000000000], [6570000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-3930000000000], [5640000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-765000000000],
    [1080000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4680000000000], [6390000000000])
    (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-4110000000000], [5445000000000]) (some (0, 4, 10))
    (some (0, 4, 10)) (.next ([-4860000000000], [6195000000000]) (some (0, 4, 10)) (some (0, 4, 10))
    (.next ([-2835000000000], [3555000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next
    ([-570000000000], [705000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-2085000000000],
    [2520000000000]) (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-945000000000], [1140000000000])
    (some (0, 4, 10)) (some (0, 4, 10)) (.next ([-3705000000000], [4275000000000]) (some (0, 4, 10))
    (some (0, 4, 10)) (.next ([-4245000000000], [4875000000000]) (some (0, 4, 6)) (some (0, 4, 6))
    (.next ([-3900000000000], [4470000000000]) (some (0, 4, 6)) (some (1, 4, 6)) (.next
    ([-5250000000000], [5985000000000]) (some (1, 4, 6)) (some (1, 4, 6)) (.next ([-4995000000000],
    [5625000000000]) (some (1, 4, 6)) (some (1, 4, 6)) (.next ([-6060000000000], [6630000000000])
    (some (1, 4, 6)) (some (1, 4, 6)) (.next ([-4275000000000], [4665000000000]) (some (1, 4, 6))
    (some (1, 4, 6)) (.next ([-3330000000000], [3525000000000]) (some (1, 4, 6)) (some (1, 4, 6))
    (.next ([-4650000000000], [4845000000000]) (some (1, 4, 6)) (some (1, 4, 6)) (.next
    ([-6810000000000], [7005000000000]) (some (1, 4, 6)) (some (1, 4, 6)) (.terminal (some (1, 4,
    6)) (some (1, 4, 6)) (some (1, 4, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan62Owner0Part1 : FanWitness := (.next ([-180000000000], [6345000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-375000000000], [7200000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-375000000000], [5355000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-555000000000], [7095000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-750000000000],
    [7380000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-750000000000], [7290000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-1125000000000], [7485000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-1455000000000], [7515000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-1500000000000], [7665000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-570000000000], [2025000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-2205000000000],
    [7800000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-180000000000], [570000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-2535000000000], [6435000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-375000000000], [945000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-2820000000000], [5970000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-180000000000], [375000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-375000000000],
    [750000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-2790000000000], [5445000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-195000000000], [375000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([-3540000000000], [6195000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([-945000000000], [1650000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([-570000000000], [945000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-3540000000000],
    [5820000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-465000000000], [750000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) fan62Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan62Owner0Part2 : FanWitness := (.next ([2280000000000], [4290000000000]) (some (9, 2, 10))
    (some (9, 2, 10)) (.next ([2085000000000], [4485000000000]) (some (9, 2, 10)) (some (9, 2, 10))
    (.next ([1710000000000], [3930000000000]) (some (9, 2, 10)) (some (9, 2, 10)) (.next
    ([315000000000], [765000000000]) (some (9, 2, 10)) (some (9, 2, 10)) (.next ([1710000000000],
    [4680000000000]) (some (9, 2, 10)) (some (9, 2, 10)) (.next ([1335000000000], [4110000000000])
    (some (9, 2, 10)) (some (9, 2, 10)) (.next ([1335000000000], [4860000000000]) (some (9, 2, 10))
    (some (9, 2, 10)) (.next ([720000000000], [2835000000000]) (some (9, 2, 10)) (some (9, 2, 10))
    (.next ([135000000000], [570000000000]) (some (9, 2, 10)) (some (9, 2, 10)) (.next
    ([435000000000], [2085000000000]) (some (0, 2, 10)) (some (0, 2, 10)) (.next ([195000000000],
    [945000000000]) (some (0, 2, 10)) (some (0, 3, 10)) (.next ([570000000000], [3705000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([630000000000], [4245000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([570000000000], [3900000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([735000000000], [5250000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next
    ([630000000000], [4995000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([570000000000],
    [6060000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([390000000000], [4275000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([195000000000], [3330000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) (.next ([195000000000], [4650000000000]) (some (0, 3, 10)) (some (0, 3, 10))
    (.next ([195000000000], [6810000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([0],
    [750000000000]) (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-15000000000], [6000000000000])
    (some (0, 3, 10)) (some (0, 3, 10)) (.next ([-30000000000], [2835000000000]) (some (0, 3, 10))
    (some (0, 3, 10)) fan62Owner0Part1))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan62Owner0Part3 : FanWitness := (.next ([6540000000000], [555000000000]) (some (7, 2, 4)) (some
    (7, 2, 4)) (.next ([6630000000000], [750000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
    ([6540000000000], [750000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([6360000000000],
    [1125000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([6060000000000], [1455000000000])
    (some (7, 2, 4)) (some (7, 2, 4)) (.next ([6165000000000], [1500000000000]) (some (7, 2, 4))
    (some (7, 2, 4)) (.next ([1455000000000], [570000000000]) (some (7, 2, 4)) (some (7, 2, 4))
    (.next ([5595000000000], [2205000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
    ([390000000000], [180000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([3900000000000],
    [2535000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([570000000000], [375000000000]) (some
    (7, 2, 4)) (some (7, 2, 4)) (.next ([3150000000000], [2820000000000]) (some (7, 2, 4)) (some (7,
    2, 4)) (.next ([195000000000], [180000000000]) (some (7, 2, 4)) (some (7, 2, 10)) (.next
    ([375000000000], [375000000000]) (some (7, 2, 10)) (some (8, 2, 10)) (.next ([2655000000000],
    [2790000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next ([180000000000], [195000000000])
    (some (8, 2, 10)) (some (8, 2, 10)) (.next ([2655000000000], [3540000000000]) (some (8, 2, 10))
    (some (9, 2, 10)) (.next ([705000000000], [945000000000]) (some (9, 2, 10)) (some (9, 2, 10))
    (.next ([375000000000], [570000000000]) (some (9, 2, 10)) (some (9, 2, 10)) (.next
    ([2280000000000], [3540000000000]) (some (9, 2, 10)) (some (9, 2, 10)) (.next ([285000000000],
    [465000000000]) (some (9, 2, 10)) (some (9, 2, 10)) (.next ([1185000000000], [2085000000000])
    (some (9, 2, 10)) (some (9, 2, 10)) (.next ([2085000000000], [3735000000000]) (some (9, 2, 10))
    (some (9, 2, 10)) (.next ([510000000000], [945000000000]) (some (9, 2, 10)) (some (9, 2, 10))
    fan62Owner0Part2))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan63Owner1Part0 : FanWitness := (.next ([4755000000000], [375000000000]) (some (0, 5, 3)) (some
    (0, 5, 3)) (.next ([3045000000000, -9000000000000], [375000000000, 0]) (some (0, 5, 3)) (some
    (0, 5, 3)) (.next ([3390000000000, -9000000000000], [1335000000000, 9000000000000]) (some (0, 5,
    3)) (some (0, 5, 3)) (.next ([2565000000000], [2115000000000, -9000000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([1710000000000, 9000000000000], [1710000000000, 9000000000000]) (some
    (0, 5, 3)) (some (0, 5, 3)) (.next ([2085000000000, 9000000000000], [3015000000000,
    -9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([2565000000000], [3825000000000])
    (some (0, 5, 3)) (some (0, 5, 3)) (.next ([1665000000000], [2535000000000]) (some (0, 5, 3))
    (some (0, 5, 3)) (.next ([1335000000000, 9000000000000], [5130000000000]) (some (0, 5, 3)) (some
    (0, 5, 3)) (.next ([855000000000, -9000000000000], [5535000000000, 9000000000000]) (some (0, 5,
    3)) (some (0, 5, 3)) (.next ([375000000000], [4725000000000]) (some (0, 5, 3)) (some (0, 5, 3))
    (.next ([0], [1710000000000, 9000000000000]) (some (0, 5, 3)) none (.next ([-30000000000],
    [4380000000000]) none none (.next ([-375000000000], [5130000000000]) none none (.next
    ([-375000000000, 0], [3420000000000, -9000000000000]) none none (.next ([-1335000000000,
    -9000000000000], [4725000000000, 0]) none none (.next ([-2115000000000, 9000000000000],
    [4680000000000, -9000000000000]) (some (1, 5, 0)) (some (1, 5, 0)) (.next ([-1710000000000,
    -9000000000000], [3420000000000, 18000000000000]) (some (1, 2, 0)) (some (1, 2, 0)) (.next
    ([-3015000000000, 9000000000000], [5100000000000]) (some (1, 2, 0)) (some (1, 2, 0)) (.next
    ([-3825000000000], [6390000000000]) (some (1, 2, 0)) (some (1, 2, 0)) (.next ([-2535000000000],
    [4200000000000]) (some (1, 2, 0)) (some (1, 2, 0)) (.next ([-5130000000000], [6465000000000,
    9000000000000]) (some (1, 2, 0)) (some (5, 2, 0)) (.next ([-5535000000000, -9000000000000],
    [6390000000000, 0]) (some (5, 2, 0)) (some (5, 2, 0)) (.next ([-4725000000000], [5100000000000])
    (some (5, 2, 0)) (some (5, 2, 0)) (.terminal (some (5, 2, 0)) (some (5, 2, 0)) (some (5, 2,
    0)))))))))))))))))))))))))))

theorem excluded56_0 : ExcludedOn (model56.B 0 ++ [step56.q]) 9000000000000 (model56.caps 0)
    (model56.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded56_1 : ExcludedOn (model56.B 1 ++ [step56.q]) 9000000000000 (model56.caps 1)
    (model56.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded56_2 : ExcludedOn (model56.B 2 ++ [step56.q]) 9000000000000 (model56.caps 2)
    (model56.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6000000000000], [1290000000000]) (some (0, 4,
      2)) (some (0, 4, 2)) (.next ([3210000000000], [2160000000000]) (some (0, 4, 2)) (some (0, 4,
      2)) (.next ([2340000000000, 9000000000000], [2790000000000, -9000000000000]) (some (0, 1, 2))
      (some (0, 1, 2)) (.next ([870000000000], [1290000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([1710000000000, 9000000000000], [5130000000000, 0]) (some (0, 1, 2)) (some (4, 1, 2))
      (.next ([630000000000], [4500000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([420000000000, 9000000000000], [7290000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([0], [4500000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-1290000000000],
      [7290000000000]) (some (4, 1, 2)) (some (4, 1, 3)) (.next ([-2160000000000], [5370000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-2790000000000, 9000000000000], [5130000000000, 0])
      (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-1290000000000], [2160000000000]) (some (4, 1, 3))
      (some (4, 2, 3)) (.next ([-5130000000000, 0], [6840000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-4500000000000], [5130000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-7290000000000, 0], [7710000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.terminal (some (4, 2, 3)) (some (4, 2, 0)) (some (4, 2, 3))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded56_4 : ExcludedOn (model56.B 4 ++ [step56.q]) 9000000000000 (model56.caps 4)
    (model56.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded56_5 : ExcludedOn (model56.B 5 ++ [step56.q]) 9000000000000 (model56.caps 5)
    (model56.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded56_6 : ExcludedOn (model56.B 6 ++ [step56.q]) 9000000000000 (model56.caps 6)
    (model56.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded56_7 : ExcludedOn (model56.B 7 ++ [step56.q]) 9000000000000 (model56.caps 7)
    (model56.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded56_8 : ExcludedOn (model56.B 8 ++ [step56.q]) 9000000000000 (model56.caps 8)
    (model56.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded56_9 : ExcludedOn (model56.B 9 ++ [step56.q]) 9000000000000 (model56.caps 9)
    (model56.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked56 : StepValid model56 9000000000000 step56 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded56_0
    · exact excluded56_1
    · exact excluded56_2
    · exact (hj rfl).elim
    · exact excluded56_4
    · exact excluded56_5
    · exact excluded56_6
    · exact excluded56_7
    · exact excluded56_8
    · exact excluded56_9
theorem next56 : model56.insert step56 = model57 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded57_0 : ExcludedOn (model57.B 0 ++ [step57.q]) 9000000000000 (model57.caps 0)
    (model57.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded57_1 : ExcludedOn (model57.B 1 ++ [step57.q]) 9000000000000 (model57.caps 1)
    (model57.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded57_3 : ExcludedOn (model57.B 3 ++ [step57.q]) 9000000000000 (model57.caps 3)
    (model57.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5895000000000, 9000000000000], [540000000000,
      -9000000000000]) (some (4, 0, 2)) (some (5, 0, 2)) (.next ([3330000000000], [435000000000])
      (some (5, 0, 2)) (some (5, 0, 2)) (.next ([4185000000000], [2250000000000]) (some (5, 0, 2))
      (some (5, 0, 2)) (.next ([3420000000000], [2580000000000]) (some (5, 0, 2)) (some (5, 0, 2))
      (.next ([2130000000000], [2580000000000]) (some (5, 0, 2)) (some (5, 0, 6))
      fan57Owner3Part0)))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded57_4 : ExcludedOn (model57.B 4 ++ [step57.q]) 9000000000000 (model57.caps 4)
    (model57.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded57_5 : ExcludedOn (model57.B 5 ++ [step57.q]) 9000000000000 (model57.caps 5)
    (model57.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded57_6 : ExcludedOn (model57.B 6 ++ [step57.q]) 9000000000000 (model57.caps 6)
    (model57.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded57_7 : ExcludedOn (model57.B 7 ++ [step57.q]) 9000000000000 (model57.caps 7)
    (model57.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded57_8 : ExcludedOn (model57.B 8 ++ [step57.q]) 9000000000000 (model57.caps 8)
    (model57.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded57_9 : ExcludedOn (model57.B 9 ++ [step57.q]) 9000000000000 (model57.caps 9)
    (model57.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked57 : StepValid model57 9000000000000 step57 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded57_0
    · exact excluded57_1
    · exact (hj rfl).elim
    · exact excluded57_3
    · exact excluded57_4
    · exact excluded57_5
    · exact excluded57_6
    · exact excluded57_7
    · exact excluded57_8
    · exact excluded57_9
theorem next57 : model57.insert step57 = model58 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded58_0 : ExcludedOn (model58.B 0 ++ [step58.q]) 9000000000000 (model58.caps 0)
    (model58.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 4 11) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded58_1 : ExcludedOn (model58.B 1 ++ [step58.q]) 9000000000000 (model58.caps 1)
    (model58.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded58_2 : ExcludedOn (model58.B 2 ++ [step58.q]) 9000000000000 (model58.caps 2)
    (model58.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded58_3 : ExcludedOn (model58.B 3 ++ [step58.q]) 9000000000000 (model58.caps 3)
    (model58.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5835000000000], [165000000000]) (some (4, 0, 2))
      (some (5, 0, 2)) (.next ([855000000000], [60000000000]) (some (5, 0, 2)) (some (5, 0, 2))
      (.next ([5895000000000, 9000000000000], [540000000000, -9000000000000]) (some (5, 0, 2)) (some
      (5, 0, 2)) (.next ([3330000000000], [435000000000]) (some (5, 0, 2)) (some (5, 0, 2)) (.next
      ([5835000000000, 9000000000000], [1455000000000, -9000000000000]) (some (5, 0, 2)) (some (5,
      0, 2)) (.next ([2415000000000], [1290000000000]) (some (5, 0, 2)) (some (5, 0, 2)) (.next
      ([4185000000000], [2250000000000]) (some (5, 0, 2)) (some (5, 0, 2)) (.next ([4125000000000],
      [3165000000000]) (some (5, 0, 2)) (some (5, 0, 2)) (.next ([2130000000000], [2580000000000])
      (some (5, 0, 2)) (some (5, 0, 2)) (.next ([1368000000000], [1797000000000]) (some (5, 0, 2))
      (some (5, 0, 3)) (.next ([1290000000000], [1710000000000]) (some (5, 0, 3)) (some (5, 6, 3))
      fan58Owner3Part0)))))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded58_5 : ExcludedOn (model58.B 5 ++ [step58.q]) 9000000000000 (model58.caps 5)
    (model58.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded58_6 : ExcludedOn (model58.B 6 ++ [step58.q]) 9000000000000 (model58.caps 6)
    (model58.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded58_7 : ExcludedOn (model58.B 7 ++ [step58.q]) 9000000000000 (model58.caps 7)
    (model58.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded58_8 : ExcludedOn (model58.B 8 ++ [step58.q]) 9000000000000 (model58.caps 8)
    (model58.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded58_9 : ExcludedOn (model58.B 9 ++ [step58.q]) 9000000000000 (model58.caps 9)
    (model58.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked58 : StepValid model58 9000000000000 step58 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded58_0
    · exact excluded58_1
    · exact excluded58_2
    · exact excluded58_3
    · exact (hj rfl).elim
    · exact excluded58_5
    · exact excluded58_6
    · exact excluded58_7
    · exact excluded58_8
    · exact excluded58_9
theorem next58 : model58.insert step58 = model59 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded59_1 : ExcludedOn (model59.B 1 ++ [step59.q]) 9000000000000 (model59.caps 1)
    (model59.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded59_2 : ExcludedOn (model59.B 2 ++ [step59.q]) 9000000000000 (model59.caps 2)
    (model59.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 3 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded59_3 : ExcludedOn (model59.B 3 ++ [step59.q]) 9000000000000 (model59.caps 3)
    (model59.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5895000000000, 9000000000000], [540000000000,
      -9000000000000]) (some (4, 0, 6)) (some (5, 0, 6)) (.next ([3330000000000], [435000000000])
      (some (5, 0, 6)) (some (5, 0, 6)) (.next ([4185000000000], [2250000000000]) (some (5, 0, 6))
      (some (5, 0, 6)) (.next ([2565000000000], [3105000000000]) (some (5, 0, 6)) (some (5, 0, 6))
      (.next ([2130000000000], [2580000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next
      ([1290000000000], [1710000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([3000000000000],
      [4632000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([3078000000000], [4842000000000])
      (some (5, 0, 6)) (some (5, 0, 6)) (.next ([2130000000000, 9000000000000], [3870000000000,
      -9000000000000]) (some (5, 0, 6)) (some (5, 6, 6)) fan59Owner3Part0)))))))))) (den :=
      9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded59_4 : ExcludedOn (model59.B 4 ++ [step59.q]) 9000000000000 (model59.caps 4)
    (model59.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4875000000000], [1875000000000]) (some (4, 0,
      5)) (some (4, 1, 5)) (.next ([3165000000000], [1710000000000]) (some (4, 1, 5)) (some (4, 1,
      5)) (.next ([1710000000000], [1830000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next
      ([2880000000000], [5040000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1710000000000],
      [3045000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1710000000000, 9000000000000],
      [4995000000000, -9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1710000000000,
      9000000000000], [5040000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1665000000000],
      [5040000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1710000000000, 9000000000000],
      [6210000000000, -9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([0, 9000000000000],
      [3165000000000, -9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([0],
      [5040000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([-1875000000000], [6750000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-1710000000000], [4875000000000]) (some (0, 1, 5))
      (some (0, 1, 5)) (.next ([-1830000000000], [3540000000000]) (some (0, 1, 5)) (some (0, 1, 5))
      (.next ([-5040000000000], [7920000000000]) (some (0, 1, 5)) (some (0, 1, 5)) (.next
      ([-3045000000000], [4755000000000]) (some (0, 1, 5)) (some (0, 5, 5)) (.next ([-4995000000000,
      9000000000000], [6705000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5040000000000],
      [6750000000000, 9000000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-5040000000000],
      [6705000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-6210000000000, 9000000000000],
      [7920000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.next ([-3165000000000, 9000000000000],
      [3165000000000]) (some (0, 5, 3)) (some (0, 5, 3)) (.terminal (some (0, 5, 3)) (some (0, 5,
      4)) (some (0, 5, 4))))))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded59_5 : ExcludedOn (model59.B 5 ++ [step59.q]) 9000000000000 (model59.caps 5)
    (model59.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7920000000000], [1080000000000]) (some (5, 0,
      2)) (some (5, 1, 2)) (.next ([4725000000000], [900000000000]) (some (5, 1, 2)) (some (5, 1,
      2)) (.next ([900000000000], [480000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next
      ([2460000000000], [5355000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([750000000000],
      [1710000000000]) (some (5, 1, 2)) (some (5, 1, 2)) (.next ([2295000000000], [5805000000000])
      (some (5, 1, 2)) (some (5, 1, 2)) (.next ([1560000000000], [4875000000000]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([1710000000000, 9000000000000], [6105000000000, 0]) (some (5, 1, 2))
      (some (5, 1, 2)) (.next ([1815000000000], [7185000000000]) (some (5, 1, 2)) (some (5, 1, 2))
      (.next ([810000000000, 9000000000000], [5625000000000, 0]) (some (5, 1, 2)) (some (5, 1, 5))
      (.next ([630000000000], [6540000000000]) (some (5, 1, 5)) (some (5, 1, 5)) (.next ([0, 0],
      [1710000000000, 9000000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([-1080000000000],
      [9000000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next ([-900000000000], [5625000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-480000000000], [1380000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([-5355000000000], [7815000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-1710000000000], [2460000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-5805000000000], [8100000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-4875000000000], [6435000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-6105000000000,
      0], [7815000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-7185000000000], [9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-5625000000000,
      0], [6435000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-6540000000000], [7170000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2,
      5)) (some (0, 2, 5)) (some (0, 2, 5))))))))))))))))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded59_6 : ExcludedOn (model59.B 6 ++ [step59.q]) 9000000000000 (model59.caps 6)
    (model59.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded59_7 : ExcludedOn (model59.B 7 ++ [step59.q]) 9000000000000 (model59.caps 7)
    (model59.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded59_8 : ExcludedOn (model59.B 8 ++ [step59.q]) 9000000000000 (model59.caps 8)
    (model59.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded59_9 : ExcludedOn (model59.B 9 ++ [step59.q]) 9000000000000 (model59.caps 9)
    (model59.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked59 : StepValid model59 9000000000000 step59 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded59_1
    · exact excluded59_2
    · exact excluded59_3
    · exact excluded59_4
    · exact excluded59_5
    · exact excluded59_6
    · exact excluded59_7
    · exact excluded59_8
    · exact excluded59_9
theorem next59 : model59.insert step59 = model60 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded60_0 : ExcludedOn (model60.B 0 ++ [step60.q]) 9000000000000 (model60.caps 0)
    (model60.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([2805000000000], [30000000000]) (some (10, 1, 4))
      (some (10, 2, 4)) (.next ([6165000000000], [180000000000]) (some (10, 2, 4)) (some (10, 2, 4))
      (.next ([6825000000000], [375000000000]) (some (10, 2, 4)) (some (10, 2, 4))
      fan60Owner0Part3))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded60_1 : ExcludedOn (model60.B 1 ++ [step60.q]) 9000000000000 (model60.caps 1)
    (model60.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3000000000000], [870000000000]) (some (5, 5, 1))
      (some (5, 5, 2)) (.next ([2520000000000, -9000000000000], [855000000000, 9000000000000]) (some
      (5, 5, 2)) (some (5, 5, 2)) (.next ([2565000000000, 9000000000000], [1665000000000,
      -9000000000000]) (some (5, 5, 2)) (some (5, 5, 2)) fan60Owner1Part0)))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded60_3 : ExcludedOn (model60.B 3 ++ [step60.q]) 9000000000000 (model60.caps 3)
    (model60.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8430000000000], [492000000000]) (some (4, 0, 6))
      (some (5, 0, 6)) (.next ([5895000000000, 9000000000000], [540000000000, -9000000000000]) (some
      (5, 0, 6)) (some (5, 0, 6)) (.next ([3330000000000], [435000000000]) (some (5, 0, 6)) (some
      (5, 0, 6)) (.next ([6180000000000], [1005000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next
      ([2850000000000], [570000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([5430000000000,
      0], [1290000000000, -9000000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next
      ([4140000000000], [1290000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([4185000000000],
      [2250000000000]) (some (5, 0, 6)) (some (5, 0, 6)) (.next ([5430000000000], [3000000000000])
      (some (5, 0, 6)) (some (5, 0, 6)) (.next ([2130000000000], [2580000000000]) (some (5, 0, 6))
      (some (5, 0, 6)) (.next ([1290000000000], [1710000000000]) (some (5, 0, 6)) (some (5, 0, 6))
      fan60Owner3Part0)))))))))))) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded60_4 : ExcludedOn (model60.B 4 ++ [step60.q]) 9000000000000 (model60.caps 4)
    (model60.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded60_5 : ExcludedOn (model60.B 5 ++ [step60.q]) 9000000000000 (model60.caps 5)
    (model60.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded60_6 : ExcludedOn (model60.B 6 ++ [step60.q]) 9000000000000 (model60.caps 6)
    (model60.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded60_7 : ExcludedOn (model60.B 7 ++ [step60.q]) 9000000000000 (model60.caps 7)
    (model60.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded60_8 : ExcludedOn (model60.B 8 ++ [step60.q]) 9000000000000 (model60.caps 8)
    (model60.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded60_9 : ExcludedOn (model60.B 9 ++ [step60.q]) 9000000000000 (model60.caps 9)
    (model60.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked60 : StepValid model60 9000000000000 step60 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded60_0
    · exact excluded60_1
    · exact (hj rfl).elim
    · exact excluded60_3
    · exact excluded60_4
    · exact excluded60_5
    · exact excluded60_6
    · exact excluded60_7
    · exact excluded60_8
    · exact excluded60_9
theorem next60 : model60.insert step60 = model61 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded61_0 : ExcludedOn (model61.B 0 ++ [step61.q]) 9000000000000 (model61.caps 0)
    (model61.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 10) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded61_2 : ExcludedOn (model61.B 2 ++ [step61.q]) 9000000000000 (model61.caps 2)
    (model61.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4440000000000], [1185000000000]) (some (0, 0,
      4)) (some (0, 1, 4)) (.next ([4245000000000], [5625000000000]) (some (0, 1, 4)) (some (0, 1,
      4)) (.next ([2280000000000, 9000000000000], [3720000000000, -9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([1710000000000, 9000000000000], [6000000000000, 0]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([375000000000, 0], [2160000000000, -9000000000000]) (some (0, 1, 4))
      (some (0, 1, 4)) (.next ([570000000000], [5430000000000]) (some (0, 1, 2)) (some (0, 1, 2))
      (.next ([375000000000], [3870000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([0],
      [5430000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-1185000000000], [5625000000000])
      (some (0, 1, 2)) (some (0, 1, 3)) (.next ([-5625000000000], [9870000000000]) (some (0, 1, 3))
      (some (0, 4, 3)) (.next ([-3720000000000, 9000000000000], [6000000000000, 0]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-6000000000000, 0], [7710000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-2160000000000, 9000000000000], [2535000000000, -9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-5430000000000], [6000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-3870000000000], [4245000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.terminal (some (0, 4, 3)) (some (0, 4, 0)) (some (0, 4, 3))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded61_3 : ExcludedOn (model61.B 3 ++ [step61.q]) 9000000000000 (model61.caps 3)
    (model61.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded61_4 : ExcludedOn (model61.B 4 ++ [step61.q]) 9000000000000 (model61.caps 4)
    (model61.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded61_5 : ExcludedOn (model61.B 5 ++ [step61.q]) 9000000000000 (model61.caps 5)
    (model61.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded61_6 : ExcludedOn (model61.B 6 ++ [step61.q]) 9000000000000 (model61.caps 6)
    (model61.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded61_7 : ExcludedOn (model61.B 7 ++ [step61.q]) 9000000000000 (model61.caps 7)
    (model61.ord 7) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4830000000000], [750000000000]) (some (2, 4, 1))
      (some (3, 4, 2)) (.next ([3120000000000, -9000000000000], [750000000000]) (some (3, 4, 2))
      (some (3, 4, 2)) (.next ([5130000000000], [1425000000000]) (some (0, 4, 2)) (some (0, 4, 2))
      (.next ([5130000000000], [4245000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([3420000000000, -9000000000000], [4245000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([2070000000000], [2760000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([1110000000000,
      -9000000000000], [1710000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([300000000000], [3495000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([0],
      [2820000000000]) (some (0, 4, 2)) (some (4, 4, 2)) (.next ([-750000000000], [5580000000000])
      (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-750000000000, 0], [3870000000000, -9000000000000])
      (some (4, 4, 2)) (some (4, 4, 2)) (.next ([-1425000000000], [6555000000000]) (some (4, 4, 2))
      (some (4, 4, 2)) (.next ([-4245000000000], [9375000000000]) (some (4, 1, 2)) (some (4, 1, 2))
      (.next ([-4245000000000, 0], [7665000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([-2760000000000], [4830000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-1710000000000, -9000000000000], [2820000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([-3495000000000], [3795000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal (some (4, 1,
      2)) (some (4, 1, 2)) (some (4, 1, 2))))))))))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded61_8 : ExcludedOn (model61.B 8 ++ [step61.q]) 9000000000000 (model61.caps 8)
    (model61.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded61_9 : ExcludedOn (model61.B 9 ++ [step61.q]) 9000000000000 (model61.caps 9)
    (model61.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked61 : StepValid model61 9000000000000 step61 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded61_0
    · exact (hj rfl).elim
    · exact excluded61_2
    · exact excluded61_3
    · exact excluded61_4
    · exact excluded61_5
    · exact excluded61_6
    · exact excluded61_7
    · exact excluded61_8
    · exact excluded61_9
theorem next61 : model61.insert step61 = model62 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded62_0 : ExcludedOn (model62.B 0 ++ [step62.q]) 9000000000000 (model62.caps 0)
    (model62.ord 0) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5985000000000], [15000000000]) (some (6, 1, 4))
      (some (7, 2, 4)) (.next ([2805000000000], [30000000000]) (some (7, 2, 4)) (some (7, 2, 4))
      (.next ([6165000000000], [180000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
      ([6825000000000], [375000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([4980000000000],
      [375000000000]) (some (7, 2, 4)) (some (7, 2, 4)) fan62Owner0Part3))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded62_2 : ExcludedOn (model62.B 2 ++ [step62.q]) 9000000000000 (model62.caps 2)
    (model62.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded62_3 : ExcludedOn (model62.B 3 ++ [step62.q]) 9000000000000 (model62.caps 3)
    (model62.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded62_4 : ExcludedOn (model62.B 4 ++ [step62.q]) 9000000000000 (model62.caps 4)
    (model62.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded62_5 : ExcludedOn (model62.B 5 ++ [step62.q]) 9000000000000 (model62.caps 5)
    (model62.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded62_6 : ExcludedOn (model62.B 6 ++ [step62.q]) 9000000000000 (model62.caps 6)
    (model62.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5985000000000, 9000000000000], [3390000000000,
      -9000000000000]) (some (3, 0, 1)) (some (3, 0, 2)) (.next ([4275000000000], [5100000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([2085000000000, 9000000000000], [3015000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1710000000000, 9000000000000],
      [7290000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1710000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-3390000000000,
      9000000000000], [9375000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-5100000000000],
      [9375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-3015000000000, 9000000000000],
      [5100000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-7290000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 3)) (.terminal (some (0, 1, 3)) (some (0, 1,
      3)) (some (0, 1, 3))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded62_7 : ExcludedOn (model62.B 7 ++ [step62.q]) 9000000000000 (model62.caps 7)
    (model62.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded62_8 : ExcludedOn (model62.B 8 ++ [step62.q]) 9000000000000 (model62.caps 8)
    (model62.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded62_9 : ExcludedOn (model62.B 9 ++ [step62.q]) 9000000000000 (model62.caps 9)
    (model62.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked62 : StepValid model62 9000000000000 step62 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded62_0
    · exact (hj rfl).elim
    · exact excluded62_2
    · exact excluded62_3
    · exact excluded62_4
    · exact excluded62_5
    · exact excluded62_6
    · exact excluded62_7
    · exact excluded62_8
    · exact excluded62_9
theorem next62 : model62.insert step62 = model63 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

theorem excluded63_1 : ExcludedOn (model63.B 1 ++ [step63.q]) 9000000000000 (model63.caps 1)
    (model63.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4350000000000], [30000000000]) (some (0, 5, 2))
      (some (0, 5, 3)) fan63Owner1Part0)) (den := 9000000000000)
      (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded63_2 : ExcludedOn (model63.B 2 ++ [step63.q]) 9000000000000 (model63.caps 2)
    (model63.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded63_3 : ExcludedOn (model63.B 3 ++ [step63.q]) 9000000000000 (model63.caps 3)
    (model63.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded63_4 : ExcludedOn (model63.B 4 ++ [step63.q]) 9000000000000 (model63.caps 4)
    (model63.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded63_5 : ExcludedOn (model63.B 5 ++ [step63.q]) 9000000000000 (model63.caps 5)
    (model63.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded63_6 : ExcludedOn (model63.B 6 ++ [step63.q]) 9000000000000 (model63.caps 6)
    (model63.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4320000000000, 9000000000000], [855000000000,
      -9000000000000]) (some (2, 0, 1)) (some (2, 0, 2)) (.next ([2565000000000], [2115000000000,
      -9000000000000]) (some (2, 0, 2)) (some (2, 0, 2)) (.next ([2610000000000], [2565000000000])
      (some (2, 0, 2)) (some (3, 0, 2)) (.next ([1710000000000, 9000000000000], [7290000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [1710000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-855000000000, 9000000000000],
      [5175000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2115000000000, 9000000000000],
      [4680000000000, -9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-2565000000000],
      [5175000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([-7290000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded63_7 : ExcludedOn (model63.B 7 ++ [step63.q]) 9000000000000 (model63.caps 7)
    (model63.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded63_8 : ExcludedOn (model63.B 8 ++ [step63.q]) 9000000000000 (model63.caps 8)
    (model63.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded63_9 : ExcludedOn (model63.B 9 ++ [step63.q]) 9000000000000 (model63.caps 9)
    (model63.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked63 : StepValid model63 9000000000000 step63 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded63_1
    · exact excluded63_2
    · exact excluded63_3
    · exact excluded63_4
    · exact excluded63_5
    · exact excluded63_6
    · exact excluded63_7
    · exact excluded63_8
    · exact excluded63_9
theorem next63 : model63.insert step63 = model64 := by
  apply Model.ext_checkpoint_owners
  intro j
  fin_cases j
  all_goals constructor
  all_goals try
    guard_target = _ ∧ _
    constructor
  all_goals try
    guard_target = (_ : List IPoint) = _
    as_aux_lemma => rfl
  all_goals try
    guard_target = (_ : List Cap) = _
    as_aux_lemma => rfl
  all_goals as_aux_lemma => rfl

end Sext190000200000
end ConwaySoifer.Simplified.Certificates
