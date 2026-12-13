/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.CheckpointOwnerProofs

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext150000160000

/-!
# Sext 150000 160000 3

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

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sext150000160000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sext150000160000

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan25Owner0Part0 : FanWitness := (.next ([-450000000000], [5625000000000]) (some (8, 3, 5))
    (some (8, 3, 5)) (.next ([-450000000000], [4500000000000]) (some (8, 3, 5)) (some (8, 3, 5))
    (.next ([-750000000000], [6300000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next
    ([-75000000000], [525000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([-306000000000,
    -5040000000000], [753000000000, 2520000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next
    ([-5100000000000], [10050000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([-5100000000000],
    [9600000000000]) (some (8, 3, 5)) (some (8, 3, 6)) (.next ([-5625000000000], [10050000000000])
    (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-525000000000], [900000000000]) (some (8, 3, 6))
    (some (8, 3, 6)) (.next ([-3150000000000], [4875000000000]) (some (8, 3, 6)) (some (8, 3, 6))
    (.next ([-3600000000000], [5325000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
    ([-3600000000000], [4800000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-3978000000000,
    -2520000000000], [5256000000000, 5040000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
    ([-4050000000000], [5250000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4428000000000,
    -2520000000000], [5706000000000, 5040000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
    ([-4500000000000], [5700000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4428000000000,
    -2520000000000], [5181000000000, 5040000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
    ([-4500000000000], [5175000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4425000000000],
    [4950000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4875000000000], [5400000000000])
    (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-5175000000000], [5550000000000]) (some (8, 3, 6))
    (some (8, 3, 6)) (.next ([-1200000000000], [1275000000000]) (some (8, 3, 6)) (some (8, 3, 6))
    (.next ([-4050000000000], [4125000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
    ([-4500000000000], [4575000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.terminal (some (8, 3,
    6)) (some (8, 3, 6)) (some (8, 3, 6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan25Owner0Part1 : FanWitness := (.next ([5550000000000], [750000000000]) (some (6, 8, 4)) (some
    (6, 8, 4)) (.next ([450000000000], [75000000000]) (some (6, 8, 4)) (some (6, 8, 4)) (.next
    ([447000000000, -2520000000000], [306000000000, 5040000000000]) (some (8, 8, 4)) (some (8, 8,
    4)) (.next ([4950000000000], [5100000000000]) (some (8, 8, 4)) (some (8, 8, 4)) (.next
    ([4500000000000], [5100000000000]) (some (8, 3, 4)) (some (8, 3, 4)) (.next ([4425000000000],
    [5625000000000]) (some (8, 3, 4)) (some (8, 3, 4)) (.next ([375000000000], [525000000000]) (some
    (8, 3, 4)) (some (8, 3, 4)) (.next ([1725000000000], [3150000000000]) (some (8, 3, 4)) (some (8,
    3, 4)) (.next ([1725000000000], [3600000000000]) (some (8, 3, 4)) (some (8, 3, 4)) (.next
    ([1200000000000], [3600000000000]) (some (8, 3, 4)) (some (8, 3, 4)) (.next ([1278000000000,
    2520000000000], [3978000000000, 2520000000000]) (some (8, 3, 4)) (some (8, 3, 5)) (.next
    ([1200000000000], [4050000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([1278000000000,
    2520000000000], [4428000000000, 2520000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next
    ([1200000000000], [4500000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([753000000000,
    2520000000000], [4428000000000, 2520000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next
    ([675000000000], [4500000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([525000000000],
    [4425000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([525000000000], [4875000000000])
    (some (8, 3, 5)) (some (8, 3, 5)) (.next ([375000000000], [5175000000000]) (some (8, 3, 5))
    (some (8, 3, 5)) (.next ([75000000000], [1200000000000]) (some (8, 3, 5)) (some (8, 3, 5))
    (.next ([75000000000], [4050000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([75000000000],
    [4500000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next ([0], [4875000000000]) (some (8, 3,
    5)) (some (8, 3, 5)) (.next ([-375000000000], [6825000000000]) (some (8, 3, 5)) (some (8, 3, 5))
    fan25Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan25Owner3Part0 : FanWitness := (.next ([375000000000], [4500000000000]) (some (6, 7, 5)) (some
    (6, 7, 5)) (.next ([0], [1350000000000, 9000000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next
    ([-225000000000, -9000000000000], [3375000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next
    ([-600000000000], [3600000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-1650000000000,
    9000000000000], [9000000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-900000000000],
    [3900000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-600000000000], [2250000000000,
    -9000000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-3000000000000], [9000000000000])
    (some (0, 7, 5)) (some (1, 7, 5)) (.next ([-900000000000], [2550000000000, -9000000000000])
    (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-3000000000000], [7650000000000, -9000000000000])
    (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-2100000000000], [5100000000000]) (some (1, 7, 5))
    (some (1, 7, 5)) (.next ([-2025000000000, 9000000000000], [4500000000000]) (some (1, 7, 5))
    (some (1, 7, 5)) (.next ([-1350000000000, -9000000000000], [2700000000000, 18000000000000])
    (some (1, 7, 5)) (some (7, 7, 5)) (.next ([-2475000000000, 9000000000000], [4500000000000])
    (some (7, 7, 5)) (some (7, 7, 5)) (.next ([-1875000000000], [2775000000000]) (some (7, 7, 5))
    (some (7, 7, 5)) (.next ([-2325000000000], [3225000000000]) (some (7, 7, 5)) (some (7, 7, 5))
    (.next ([-3375000000000], [4500000000000]) (some (7, 7, 5)) (some (7, 7, 5)) (.next
    ([-1875000000000], [2475000000000]) (some (7, 7, 5)) (some (7, 7, 5)) (.next ([-2325000000000],
    [2925000000000]) (some (7, 7, 5)) (some (7, 7, 5)) (.next ([-3600000000000, 0], [4350000000000,
    9000000000000]) (some (7, 7, 5)) (some (7, 7, 5)) (.next ([-4500000000000], [5325000000000])
    (some (7, 7, 5)) (some (7, 7, 5)) (.next ([-3825000000000], [4500000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-3900000000000, 0], [4350000000000, 9000000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-4500000000000], [4875000000000]) (some (7, 4, 5)) (some (7, 4, 5))
    (.terminal (some (7, 4, 5)) (some (7, 4, 5)) (some (7, 4, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan26Owner3Part0 : FanWitness := (.next ([450000000000, 9000000000000], [3900000000000]) (some
    (6, 3, 7)) (some (6, 3, 7)) (.next ([0], [1350000000000, 9000000000000]) (some (6, 3, 7)) (some
    (6, 3, 7)) (.next ([-225000000000, -9000000000000], [3375000000000]) (some (0, 3, 7)) (some (0,
    4, 7)) (.next ([-600000000000], [3600000000000]) (some (0, 4, 7)) (some (0, 4, 7)) (.next
    ([-1350000000000, -9000000000000], [7950000000000, 9000000000000]) (some (0, 4, 7)) (some (0, 4,
    7)) (.next ([-675000000000, -9000000000000], [3825000000000]) (some (0, 4, 7)) (some (0, 4, 7))
    (.next ([-900000000000], [3900000000000]) (some (0, 4, 7)) (some (0, 4, 7)) (.next
    ([-600000000000], [2250000000000, -9000000000000]) (some (0, 4, 7)) (some (0, 4, 7)) (.next
    ([-900000000000], [2550000000000, -9000000000000]) (some (0, 4, 7)) (some (1, 4, 7)) (.next
    ([-3600000000000], [9600000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-3900000000000],
    [9600000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-2025000000000, 9000000000000],
    [4500000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-1350000000000, -9000000000000],
    [2700000000000, 18000000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-2475000000000,
    9000000000000], [4500000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-4500000000000],
    [7725000000000]) (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-4500000000000], [7275000000000])
    (some (1, 4, 7)) (some (1, 4, 7)) (.next ([-1875000000000], [2775000000000]) (some (1, 4, 7))
    (some (1, 7, 7)) (.next ([-2325000000000], [3225000000000]) (some (1, 7, 7)) (some (1, 7, 7))
    (.next ([-3375000000000], [4500000000000]) (some (1, 7, 7)) (some (1, 7, 7)) (.next
    ([-1875000000000], [2475000000000]) (some (1, 7, 7)) (some (1, 7, 7)) (.next ([-2325000000000],
    [2925000000000]) (some (1, 7, 7)) (some (1, 7, 7)) (.next ([-3600000000000, 0], [4350000000000,
    9000000000000]) (some (1, 7, 7)) (some (1, 7, 7)) (.next ([-3825000000000], [4500000000000])
    (some (1, 7, 7)) (some (1, 7, 7)) (.next ([-3900000000000, 0], [4350000000000, 9000000000000])
    (some (1, 7, 7)) (some (1, 7, 7)) (.terminal (some (1, 7, 7)) (some (1, 7, 5)) (some (1, 7,
    7)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan27Owner0Part0 : FanWitness := (.next ([-2325000000000], [7725000000000]) (some (8, 8, 5))
    (some (8, 8, 5)) (.next ([-2850000000000], [8250000000000]) (some (8, 3, 5)) (some (8, 3, 5))
    (.next ([-2775000000000], [7725000000000]) (some (8, 3, 5)) (some (8, 3, 5)) (.next
    ([-306000000000, -5040000000000], [753000000000, 2520000000000]) (some (8, 3, 5)) (some (8, 3,
    5)) (.next ([-447000000000, 2520000000000], [828000000000, 2520000000000]) (some (8, 3, 5))
    (some (8, 3, 5)) (.next ([-525000000000], [900000000000]) (some (8, 3, 5)) (some (8, 3, 6))
    (.next ([-3150000000000], [4875000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
    ([-3600000000000], [5325000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-3600000000000],
    [4800000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-3978000000000, -2520000000000],
    [5256000000000, 5040000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4050000000000],
    [5250000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4428000000000, -2520000000000],
    [5706000000000, 5040000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4500000000000],
    [5700000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-7650000000000], [9450000000000])
    (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4428000000000, -2520000000000], [5181000000000,
    5040000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4500000000000], [5175000000000])
    (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-6900000000000], [7800000000000]) (some (8, 3, 6))
    (some (8, 3, 6)) (.next ([-8031000000000, -5040000000000], [9003000000000, 2520000000000]) (some
    (8, 3, 6)) (some (8, 3, 6)) (.next ([-8025000000000], [8925000000000]) (some (8, 3, 6)) (some
    (8, 3, 6)) (.next ([-4875000000000], [5400000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
    ([-7725000000000], [8250000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-1200000000000],
    [1275000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4050000000000], [4125000000000])
    (some (8, 3, 6)) (some (8, 3, 6)) (.next ([-4500000000000], [4575000000000]) (some (8, 3, 6))
    (some (8, 3, 6)) (.terminal (some (8, 3, 6)) (some (8, 3, 6)) (some (8, 3,
    6)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan27Owner0Part1 : FanWitness := (.next ([447000000000, -2520000000000], [306000000000,
    5040000000000]) (some (7, 8, 4)) (some (7, 8, 4)) (.next ([381000000000, 5040000000000],
    [447000000000, -2520000000000]) (some (7, 8, 4)) (some (0, 8, 4)) (.next ([375000000000],
    [525000000000]) (some (0, 8, 4)) (some (0, 8, 4)) (.next ([1725000000000], [3150000000000])
    (some (0, 8, 4)) (some (0, 8, 4)) (.next ([1725000000000], [3600000000000]) (some (0, 8, 4))
    (some (0, 8, 4)) (.next ([1200000000000], [3600000000000]) (some (0, 8, 4)) (some (0, 8, 4))
    (.next ([1278000000000, 2520000000000], [3978000000000, 2520000000000]) (some (0, 8, 4)) (some
    (0, 8, 5)) (.next ([1200000000000], [4050000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next
    ([1278000000000, 2520000000000], [4428000000000, 2520000000000]) (some (0, 8, 5)) (some (0, 8,
    5)) (.next ([1200000000000], [4500000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next
    ([1800000000000], [7650000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([753000000000,
    2520000000000], [4428000000000, 2520000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next
    ([675000000000], [4500000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([900000000000],
    [6900000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([972000000000, -2520000000000],
    [8031000000000, 5040000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([900000000000],
    [8025000000000]) (some (0, 8, 5)) (some (0, 8, 5)) (.next ([525000000000], [4875000000000])
    (some (0, 8, 5)) (some (0, 8, 5)) (.next ([525000000000], [7725000000000]) (some (0, 8, 5))
    (some (0, 8, 5)) (.next ([75000000000], [1200000000000]) (some (0, 8, 5)) (some (8, 8, 5))
    (.next ([75000000000], [4050000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next ([75000000000],
    [4500000000000]) (some (8, 8, 5)) (some (8, 8, 5)) (.next ([0], [4875000000000]) (some (8, 8,
    5)) (some (8, 8, 5)) (.next ([-450000000000], [4500000000000]) (some (8, 8, 5)) (some (8, 8, 5))
    (.next ([-75000000000], [525000000000]) (some (8, 8, 5)) (some (8, 8, 5))
    fan27Owner0Part0))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan28Owner3Part0 : FanWitness := (.next ([900000000000, 9000000000000], [7275000000000,
    -9000000000000]) (some (6, 7, 7)) (some (6, 7, 7)) (.next ([0], [1350000000000, 9000000000000])
    (some (6, 7, 5)) (some (6, 7, 5)) (.next ([-450000000000], [8625000000000]) (some (0, 7, 5))
    (some (0, 7, 5)) (.next ([-225000000000, -9000000000000], [3375000000000]) (some (0, 7, 5))
    (some (0, 7, 5)) (.next ([-600000000000], [3600000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-675000000000, -9000000000000], [3825000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-1800000000000, -9000000000000], [8625000000000]) (some (0, 7, 5)) (some (0, 7, 5))
    (.next ([-900000000000], [3900000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next
    ([-1125000000000], [4800000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-600000000000],
    [2250000000000, -9000000000000]) (some (0, 7, 5)) (some (0, 7, 5)) (.next ([-1575000000000],
    [5250000000000]) (some (0, 7, 5)) (some (1, 7, 5)) (.next ([-900000000000], [2550000000000,
    -9000000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-3450000000000], [8025000000000])
    (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-2025000000000, 9000000000000], [4500000000000])
    (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-1350000000000, -9000000000000], [2700000000000,
    18000000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-2475000000000, 9000000000000],
    [4500000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-1875000000000], [2775000000000])
    (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-2325000000000], [3225000000000]) (some (1, 7, 5))
    (some (1, 7, 5)) (.next ([-3375000000000], [4500000000000]) (some (1, 7, 5)) (some (1, 7, 5))
    (.next ([-1875000000000], [2475000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next
    ([-2325000000000], [2925000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-3600000000000,
    0], [4350000000000, 9000000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-3825000000000],
    [4500000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.next ([-7275000000000, 9000000000000],
    [8175000000000]) (some (1, 7, 5)) (some (1, 7, 5)) (.terminal (some (1, 7, 5)) (some (1, 7, 5))
    (some (1, 7, 5)))))))))))))))))))))))))))

/-- Shared exact orientation-fan tail for this local exclusion. -/
def fan31Owner3Part0 : FanWitness := (.next ([600000000000], [2325000000000]) (some (7, 2, 5)) (some
    (7, 3, 5)) (.next ([750000000000, 9000000000000], [3600000000000]) (some (7, 3, 5)) (some (7, 3,
    5)) (.next ([675000000000], [3825000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next
    ([450000000000, 9000000000000], [3900000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([0],
    [1350000000000, 9000000000000]) (some (7, 3, 5)) (some (7, 3, 5)) (.next ([-225000000000,
    -9000000000000], [3375000000000]) (some (7, 3, 5)) (some (7, 4, 5)) (.next ([-600000000000],
    [3600000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-675000000000, -9000000000000],
    [3825000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-900000000000], [3900000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-600000000000], [2250000000000, -9000000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-900000000000], [2550000000000, -9000000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-2925000000000], [6825000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-2025000000000, 9000000000000], [4500000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-1350000000000, -9000000000000], [2700000000000, 18000000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-4800000000000], [9300000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-5250000000000], [9750000000000]) (some (7, 4, 5)) (some (7, 4, 5))
    (.next ([-1875000000000], [2775000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next
    ([-2325000000000], [3225000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-3375000000000],
    [4500000000000]) (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-1875000000000], [2475000000000])
    (some (7, 4, 5)) (some (7, 4, 5)) (.next ([-2325000000000], [2925000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-3600000000000, 0], [4350000000000, 9000000000000]) (some (7, 4, 5))
    (some (7, 4, 5)) (.next ([-3825000000000], [4500000000000]) (some (7, 4, 5)) (some (7, 4, 5))
    (.next ([-3900000000000, 0], [4350000000000, 9000000000000]) (some (7, 4, 5)) (some (7, 4, 5))
    (.terminal (some (7, 4, 5)) (some (7, 4, 5)) (some (7, 4, 5)))))))))))))))))))))))))))

theorem excluded24_0 : ExcludedOn (model24.B 0 ++ [step24.q]) 9000000000000 (model24.caps 0)
    (model24.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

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

theorem excluded24_4 : ExcludedOn (model24.B 4 ++ [step24.q]) 9000000000000 (model24.caps 4)
    (model24.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 5) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded24_5 : ExcludedOn (model24.B 5 ++ [step24.q]) 9000000000000 (model24.caps 5)
    (model24.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
  apply ExclusionHint.sound (.witnessedFan (.next ([4575000000000], [1425000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([3900000000000], [3225000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([2775000000000], [2550000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([3900000000000], [6000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0],
      [5325000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1425000000000], [6000000000000])
      (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3225000000000], [7125000000000]) (some (0, 1, 3))
      (some (0, 3, 3)) (.next ([-2550000000000], [5325000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-6000000000000], [9900000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded24_9 : ExcludedOn (model24.B 9 ++ [step24.q]) 9000000000000 (model24.caps 9)
    (model24.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact (hj rfl).elim
    · exact excluded24_4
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
  apply ExclusionHint.sound (.witnessedFan (.next ([6450000000000], [375000000000]) (some (6, 8, 3))
      (some (6, 8, 4)) (.next ([5175000000000], [450000000000]) (some (6, 8, 4)) (some (6, 8, 4))
      (.next ([4050000000000], [450000000000]) (some (6, 8, 4)) (some (6, 8, 4))
      fan25Owner0Part1))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded25_1 : ExcludedOn (model25.B 1 ++ [step25.q]) 9000000000000 (model25.caps 1)
    (model25.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_2 : ExcludedOn (model25.B 2 ++ [step25.q]) 9000000000000 (model25.caps 2)
    (model25.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_3 : ExcludedOn (model25.B 3 ++ [step25.q]) 9000000000000 (model25.caps 3)
    (model25.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3150000000000, -9000000000000], [225000000000,
      9000000000000]) (some (5, 7, 4)) (some (6, 7, 4)) (.next ([3000000000000], [600000000000])
      (some (6, 7, 4)) (some (6, 7, 4)) (.next ([7350000000000, 9000000000000], [1650000000000,
      -9000000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next ([3000000000000], [900000000000])
      (some (6, 7, 4)) (some (6, 7, 4)) (.next ([1650000000000, -9000000000000], [600000000000])
      (some (6, 7, 4)) (some (6, 7, 4)) (.next ([6000000000000], [3000000000000]) (some (6, 7, 4))
      (some (6, 7, 4)) (.next ([1650000000000, -9000000000000], [900000000000]) (some (6, 7, 4))
      (some (6, 7, 4)) (.next ([4650000000000, -9000000000000], [3000000000000]) (some (6, 7, 4))
      (some (6, 7, 4)) (.next ([3000000000000], [2100000000000]) (some (6, 7, 4)) (some (6, 7, 4))
      (.next ([2475000000000, 9000000000000], [2025000000000, -9000000000000]) (some (6, 7, 4))
      (some (6, 7, 4)) (.next ([1350000000000, 9000000000000], [1350000000000, 9000000000000]) (some
      (6, 7, 4)) (some (6, 7, 4)) (.next ([2025000000000, 9000000000000], [2475000000000,
      -9000000000000]) (some (6, 7, 4)) (some (6, 7, 4)) (.next ([900000000000], [1875000000000])
      (some (6, 7, 4)) (some (6, 7, 5)) (.next ([900000000000], [2325000000000]) (some (6, 7, 5))
      (some (6, 7, 5)) (.next ([1125000000000], [3375000000000]) (some (6, 7, 5)) (some (6, 7, 5))
      (.next ([600000000000], [1875000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next
      ([600000000000], [2325000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([750000000000,
      9000000000000], [3600000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([825000000000],
      [4500000000000]) (some (6, 7, 5)) (some (6, 7, 5)) (.next ([675000000000], [3825000000000])
      (some (6, 7, 5)) (some (6, 7, 5)) (.next ([450000000000, 9000000000000], [3900000000000])
      (some (6, 7, 5)) (some (6, 7, 5)) fan25Owner3Part0)))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded25_5 : ExcludedOn (model25.B 5 ++ [step25.q]) 9000000000000 (model25.caps 5)
    (model25.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 3) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded25_9 : ExcludedOn (model25.B 9 ++ [step25.q]) 9000000000000 (model25.caps 9)
    (model25.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded25_2
    · exact excluded25_3
    · exact (hj rfl).elim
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

theorem excluded26_0 : ExcludedOn (model26.B 0 ++ [step26.q]) 9000000000000 (model26.caps 0)
    (model26.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 8) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_1 : ExcludedOn (model26.B 1 ++ [step26.q]) 9000000000000 (model26.caps 1)
    (model26.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_3 : ExcludedOn (model26.B 3 ++ [step26.q]) 9000000000000 (model26.caps 3)
    (model26.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3150000000000, -9000000000000], [225000000000,
      9000000000000]) (some (5, 1, 7)) (some (6, 2, 7)) (.next ([3000000000000], [600000000000])
      (some (6, 2, 7)) (some (6, 2, 7)) (.next ([6600000000000], [1350000000000, 9000000000000])
      (some (6, 2, 7)) (some (6, 2, 7)) (.next ([3150000000000, -9000000000000], [675000000000,
      9000000000000]) (some (6, 2, 7)) (some (6, 2, 7)) (.next ([3000000000000], [900000000000])
      (some (6, 2, 7)) (some (6, 2, 7)) (.next ([1650000000000, -9000000000000], [600000000000])
      (some (6, 2, 7)) (some (6, 2, 7)) (.next ([1650000000000, -9000000000000], [900000000000])
      (some (6, 2, 7)) (some (6, 2, 7)) (.next ([6000000000000], [3600000000000]) (some (6, 2, 7))
      (some (6, 2, 7)) (.next ([5700000000000], [3900000000000]) (some (6, 2, 7)) (some (6, 2, 7))
      (.next ([2475000000000, 9000000000000], [2025000000000, -9000000000000]) (some (6, 2, 7))
      (some (6, 2, 7)) (.next ([1350000000000, 9000000000000], [1350000000000, 9000000000000]) (some
      (6, 2, 7)) (some (6, 2, 7)) (.next ([2025000000000, 9000000000000], [2475000000000,
      -9000000000000]) (some (6, 2, 7)) (some (6, 2, 7)) (.next ([3225000000000], [4500000000000])
      (some (6, 2, 7)) (some (6, 2, 7)) (.next ([2775000000000], [4500000000000]) (some (6, 2, 7))
      (some (6, 2, 7)) (.next ([900000000000], [1875000000000]) (some (6, 2, 7)) (some (6, 2, 7))
      (.next ([900000000000], [2325000000000]) (some (6, 2, 7)) (some (6, 2, 7)) (.next
      ([1125000000000], [3375000000000]) (some (6, 2, 7)) (some (6, 2, 7)) (.next ([600000000000],
      [1875000000000]) (some (6, 2, 7)) (some (6, 2, 7)) (.next ([600000000000], [2325000000000])
      (some (6, 2, 7)) (some (6, 3, 7)) (.next ([750000000000, 9000000000000], [3600000000000])
      (some (6, 3, 7)) (some (6, 3, 7)) (.next ([675000000000], [3825000000000]) (some (6, 3, 7))
      (some (6, 3, 7)) fan26Owner3Part0)))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded26_4 : ExcludedOn (model26.B 4 ++ [step26.q]) 9000000000000 (model26.caps 4)
    (model26.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_5 : ExcludedOn (model26.B 5 ++ [step26.q]) 9000000000000 (model26.caps 5)
    (model26.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_6 : ExcludedOn (model26.B 6 ++ [step26.q]) 9000000000000 (model26.caps 6)
    (model26.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_7 : ExcludedOn (model26.B 7 ++ [step26.q]) 9000000000000 (model26.caps 7)
    (model26.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_8 : ExcludedOn (model26.B 8 ++ [step26.q]) 9000000000000 (model26.caps 8)
    (model26.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded26_9 : ExcludedOn (model26.B 9 ++ [step26.q]) 9000000000000 (model26.caps 9)
    (model26.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked26 : StepValid model26 9000000000000 step26 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact excluded26_0
    · exact excluded26_1
    · exact (hj rfl).elim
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
  apply ExclusionHint.sound (.witnessedFan (.next ([4050000000000], [450000000000]) (some (6, 8, 3))
      (some (6, 8, 4)) (.next ([450000000000], [75000000000]) (some (6, 8, 4)) (some (6, 8, 4))
      (.next ([5400000000000], [2325000000000]) (some (6, 8, 4)) (some (6, 8, 4)) (.next
      ([5400000000000], [2850000000000]) (some (6, 8, 4)) (some (6, 8, 4)) (.next ([4950000000000],
      [2775000000000]) (some (7, 8, 4)) (some (7, 8, 4)) fan27Owner0Part1))))))
      (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded27_1 : ExcludedOn (model27.B 1 ++ [step27.q]) 9000000000000 (model27.caps 1)
    (model27.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_2 : ExcludedOn (model27.B 2 ++ [step27.q]) 9000000000000 (model27.caps 2)
    (model27.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_3 : ExcludedOn (model27.B 3 ++ [step27.q]) 9000000000000 (model27.caps 3)
    (model27.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_4 : ExcludedOn (model27.B 4 ++ [step27.q]) 9000000000000 (model27.caps 4)
    (model27.ord 4) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([7275000000000], [375000000000]) (some (3, 0, 4))
      (some (3, 1, 4)) (.next ([1950000000000], [375000000000]) (some (3, 1, 4)) (some (3, 1, 4))
      (.next ([3000000000000], [2325000000000]) (some (3, 1, 4)) (some (3, 4, 4)) (.next
      ([1350000000000, 9000000000000], [1650000000000, -9000000000000]) (some (3, 4, 4)) (some (3,
      4, 4)) (.next ([2625000000000], [4650000000000]) (some (3, 4, 4)) (some (3, 4, 4)) (.next
      ([1350000000000, 9000000000000], [5325000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([975000000000, 9000000000000], [7650000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next
      ([0], [5325000000000]) (some (3, 4, 2)) (some (3, 4, 2)) (.next ([-375000000000],
      [7650000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-375000000000], [2325000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([-2325000000000], [5325000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-1650000000000, 9000000000000], [3000000000000]) (some (0, 4, 2))
      (some (0, 4, 2)) (.next ([-4650000000000], [7275000000000]) (some (0, 4, 2)) (some (0, 4, 3))
      (.next ([-5325000000000], [6675000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.next ([-7650000000000], [8625000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4, 3))
      (.terminal (some (0, 4, 3)) (some (0, 4, 3)) (some (0, 4, 3))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded27_6 : ExcludedOn (model27.B 6 ++ [step27.q]) 9000000000000 (model27.caps 6)
    (model27.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_7 : ExcludedOn (model27.B 7 ++ [step27.q]) 9000000000000 (model27.caps 7)
    (model27.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_8 : ExcludedOn (model27.B 8 ++ [step27.q]) 9000000000000 (model27.caps 8)
    (model27.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded27_9 : ExcludedOn (model27.B 9 ++ [step27.q]) 9000000000000 (model27.caps 9)
    (model27.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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
    · exact excluded27_3
    · exact excluded27_4
    · exact (hj rfl).elim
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

theorem excluded28_1 : ExcludedOn (model28.B 1 ++ [step28.q]) 9000000000000 (model28.caps 1)
    (model28.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8025000000000, -9000000000000], [525000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([1350000000000, 9000000000000],
      [1350000000000, 9000000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([2175000000000,
      9000000000000], [7200000000000, -9000000000000]) (some (3, 3, 2)) (some (3, 3, 2)) (.next
      ([825000000000], [8550000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([0, 0],
      [1350000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-525000000000,
      -9000000000000], [8550000000000, 0]) (some (3, 1, 0)) (some (3, 1, 0)) (.next
      ([-1350000000000, -9000000000000], [2700000000000, 18000000000000]) (some (3, 1, 0)) (some (3,
      1, 0)) (.next ([-7200000000000, 9000000000000], [9375000000000]) (some (3, 1, 0)) (some (3, 1,
      0)) (.next ([-8550000000000], [9375000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.terminal
      (some (3, 1, 0)) (some (3, 1, 0)) (some (3, 1, 0))))))))))))) (den := 9000000000000) (fuel :=
      12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded28_2 : ExcludedOn (model28.B 2 ++ [step28.q]) 9000000000000 (model28.caps 2)
    (model28.ord 2) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6150000000000], [2025000000000]) (some (0, 3,
      1)) (some (0, 3, 1)) (.next ([1350000000000, 9000000000000], [2400000000000, 0]) (some (0, 3,
      1)) (some (0, 3, 1)) (.next ([1725000000000, 9000000000000], [6825000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 1)) (.next ([375000000000], [8175000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([0], [2400000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-2025000000000], [8175000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next ([-2400000000000,
      0], [3750000000000, 9000000000000]) (some (0, 3, 2)) (some (3, 3, 2)) (.next ([-6825000000000,
      9000000000000], [8550000000000, 0]) (some (3, 3, 2)) (some (3, 3, 2)) (.next
      ([-8175000000000], [8550000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (3, 1,
      2)) (some (3, 1, 0)) (some (3, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12)
      (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded28_3 : ExcludedOn (model28.B 3 ++ [step28.q]) 9000000000000 (model28.caps 3)
    (model28.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([8175000000000], [450000000000]) (some (5, 1, 7))
      (some (6, 2, 7)) (.next ([3150000000000, -9000000000000], [225000000000, 9000000000000]) (some
      (6, 2, 7)) (some (6, 2, 7)) (.next ([3000000000000], [600000000000]) (some (6, 2, 7)) (some
      (6, 2, 7)) (.next ([3150000000000, -9000000000000], [675000000000, 9000000000000]) (some (6,
      2, 7)) (some (6, 2, 7)) (.next ([6825000000000, -9000000000000], [1800000000000,
      9000000000000]) (some (6, 2, 7)) (some (6, 2, 7)) (.next ([3000000000000], [900000000000])
      (some (6, 2, 7)) (some (6, 2, 7)) (.next ([3675000000000], [1125000000000]) (some (6, 2, 7))
      (some (6, 2, 7)) (.next ([1650000000000, -9000000000000], [600000000000]) (some (6, 2, 7))
      (some (6, 2, 7)) (.next ([3675000000000], [1575000000000]) (some (6, 2, 7)) (some (6, 2, 7))
      (.next ([1650000000000, -9000000000000], [900000000000]) (some (6, 2, 7)) (some (6, 2, 7))
      (.next ([4575000000000], [3450000000000]) (some (6, 2, 7)) (some (6, 2, 7)) (.next
      ([2475000000000, 9000000000000], [2025000000000, -9000000000000]) (some (6, 2, 7)) (some (6,
      2, 7)) (.next ([1350000000000, 9000000000000], [1350000000000, 9000000000000]) (some (6, 2,
      7)) (some (6, 7, 7)) (.next ([2025000000000, 9000000000000], [2475000000000, -9000000000000])
      (some (6, 7, 7)) (some (6, 7, 7)) (.next ([900000000000], [1875000000000]) (some (6, 7, 7))
      (some (6, 7, 7)) (.next ([900000000000], [2325000000000]) (some (6, 7, 7)) (some (6, 7, 7))
      (.next ([1125000000000], [3375000000000]) (some (6, 7, 7)) (some (6, 7, 7)) (.next
      ([600000000000], [1875000000000]) (some (6, 7, 7)) (some (6, 7, 7)) (.next ([600000000000],
      [2325000000000]) (some (6, 7, 7)) (some (6, 7, 7)) (.next ([750000000000, 9000000000000],
      [3600000000000]) (some (6, 7, 7)) (some (6, 7, 7)) (.next ([675000000000], [3825000000000])
      (some (6, 7, 7)) (some (6, 7, 7)) fan28Owner3Part0)))))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded28_4 : ExcludedOn (model28.B 4 ++ [step28.q]) 9000000000000 (model28.caps 4)
    (model28.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_5 : ExcludedOn (model28.B 5 ++ [step28.q]) 9000000000000 (model28.caps 5)
    (model28.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded28_9 : ExcludedOn (model28.B 9 ++ [step28.q]) 9000000000000 (model28.caps 9)
    (model28.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked28 : StepValid model28 9000000000000 step28 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded28_1
    · exact excluded28_2
    · exact excluded28_3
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

theorem excluded29_1 : ExcludedOn (model29.B 1 ++ [step29.q]) 9000000000000 (model29.caps 1)
    (model29.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_2 : ExcludedOn (model29.B 2 ++ [step29.q]) 9000000000000 (model29.caps 2)
    (model29.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_3 : ExcludedOn (model29.B 3 ++ [step29.q]) 9000000000000 (model29.caps 3)
    (model29.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_4 : ExcludedOn (model29.B 4 ++ [step29.q]) 9000000000000 (model29.caps 4)
    (model29.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_5 : ExcludedOn (model29.B 5 ++ [step29.q]) 9000000000000 (model29.caps 5)
    (model29.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([5475000000000], [1875000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([5475000000000, 9000000000000], [2250000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([4125000000000], [3600000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1125000000000], [2475000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([375000000000], [1350000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next
      ([1725000000000], [6225000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([1350000000000,
      9000000000000], [6600000000000, 0]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0, 0],
      [1350000000000, 9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-1875000000000],
      [7350000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-2250000000000, 9000000000000],
      [7725000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3600000000000],
      [7725000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-2475000000000], [3600000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1350000000000], [1725000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-6225000000000], [7950000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-6600000000000, 0], [7950000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded29_6 : ExcludedOn (model29.B 6 ++ [step29.q]) 9000000000000 (model29.caps 6)
    (model29.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3600000000000], [1275000000000]) (some (2, 0,
      1)) (some (2, 0, 2)) (.next ([4875000000000], [4050000000000, -9000000000000]) (some (2, 0,
      2)) (some (2, 0, 2)) (.next ([1350000000000, 9000000000000], [7650000000000, -9000000000000])
      (some (2, 0, 2)) (some (3, 0, 2)) (.next ([75000000000, 9000000000000], [3525000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [1350000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-1275000000000], [4875000000000])
      (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-4050000000000, 9000000000000], [8925000000000,
      -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-7650000000000, 9000000000000],
      [9000000000000, 0]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-3525000000000, 9000000000000],
      [3600000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded29_7 : ExcludedOn (model29.B 7 ++ [step29.q]) 9000000000000 (model29.caps 7)
    (model29.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_8 : ExcludedOn (model29.B 8 ++ [step29.q]) 9000000000000 (model29.caps 8)
    (model29.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded29_9 : ExcludedOn (model29.B 9 ++ [step29.q]) 9000000000000 (model29.caps 9)
    (model29.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked29 : StepValid model29 9000000000000 step29 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded29_1
    · exact excluded29_2
    · exact excluded29_3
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

theorem excluded30_1 : ExcludedOn (model30.B 1 ++ [step30.q]) 9000000000000 (model30.caps 1)
    (model30.ord 1) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([4275000000000], [3825000000000, -9000000000000])
      (some (0, 3, 1)) (some (0, 3, 2)) (.next ([1350000000000, 9000000000000], [1350000000000,
      9000000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([4275000000000], [5175000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([2925000000000, -9000000000000], [6525000000000,
      9000000000000]) (some (0, 3, 2)) none (.next ([0, 0], [1350000000000, 9000000000000]) none
      none (.next ([-3825000000000, 9000000000000], [8100000000000, -9000000000000]) (some (3, 3,
      0)) (some (3, 3, 0)) (.next ([-1350000000000, -9000000000000], [2700000000000,
      18000000000000]) (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-5175000000000], [9450000000000])
      (some (3, 1, 0)) (some (3, 1, 0)) (.next ([-6525000000000, -9000000000000], [9450000000000,
      0]) (some (3, 1, 0)) (some (3, 1, 0)) (.terminal (some (3, 1, 0)) (some (3, 1, 0)) (some (3,
      1, 0))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1 100
      (by decide +kernel)
  certify_fan

theorem excluded30_2 : ExcludedOn (model30.B 2 ++ [step30.q]) 9000000000000 (model30.caps 2)
    (model30.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_3 : ExcludedOn (model30.B 3 ++ [step30.q]) 9000000000000 (model30.caps 3)
    (model30.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 7) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_4 : ExcludedOn (model30.B 4 ++ [step30.q]) 9000000000000 (model30.caps 4)
    (model30.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_5 : ExcludedOn (model30.B 5 ++ [step30.q]) 9000000000000 (model30.caps 5)
    (model30.ord 5) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([6075000000000], [2100000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([6075000000000, 9000000000000], [2475000000000, -9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([4725000000000], [3825000000000]) (some (3, 1, 2))
      (some (3, 1, 2)) (.next ([1950000000000], [1875000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([375000000000], [1350000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next
      ([1725000000000], [6225000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([1350000000000,
      9000000000000], [6600000000000, 0]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([0, 0],
      [1350000000000, 9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([-2100000000000],
      [8175000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-2475000000000, 9000000000000],
      [8550000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3825000000000],
      [8550000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1875000000000], [3825000000000])
      (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-1350000000000], [1725000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([-6225000000000], [7950000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.next ([-6600000000000, 0], [7950000000000, 9000000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded30_6 : ExcludedOn (model30.B 6 ++ [step30.q]) 9000000000000 (model30.caps 6)
    (model30.ord 6) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3825000000000], [450000000000]) (some (2, 0, 1))
      (some (2, 0, 2)) (.next ([4275000000000], [3825000000000, -9000000000000]) (some (2, 0, 2))
      (some (2, 0, 2)) (.next ([900000000000, 9000000000000], [2925000000000, -9000000000000]) (some
      (2, 0, 2)) (some (3, 0, 2)) (.next ([1350000000000, 9000000000000], [7650000000000,
      -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0], [1350000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-450000000000], [4275000000000])
      (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-3825000000000, 9000000000000], [8100000000000,
      -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-2925000000000, 9000000000000],
      [3825000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-7650000000000, 9000000000000],
      [9000000000000, 0]) (some (0, 1, 2)) (some (0, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1,
      2)) (some (0, 1, 2))))))))))))) (den := 9000000000000) (fuel := 12) (by decide +kernel) 0 1
      100 (by decide +kernel)
  certify_fan

theorem excluded30_7 : ExcludedOn (model30.B 7 ++ [step30.q]) 9000000000000 (model30.caps 7)
    (model30.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_8 : ExcludedOn (model30.B 8 ++ [step30.q]) 9000000000000 (model30.caps 8)
    (model30.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded30_9 : ExcludedOn (model30.B 9 ++ [step30.q]) 9000000000000 (model30.caps 9)
    (model30.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem checked30 : StepValid model30 9000000000000 step30 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply forall_checkpoint_owners
    all_goals intro hj
    · exact (hj rfl).elim
    · exact excluded30_1
    · exact excluded30_2
    · exact excluded30_3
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
  refine exclude_checkpoint (.pair 0 6) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_1 : ExcludedOn (model31.B 1 ++ [step31.q]) 9000000000000 (model31.caps 1)
    (model31.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_2 : ExcludedOn (model31.B 2 ++ [step31.q]) 9000000000000 (model31.caps 2)
    (model31.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_3 : ExcludedOn (model31.B 3 ++ [step31.q]) 9000000000000 (model31.caps 3)
    (model31.ord 3) 0 1 100 := by
  apply ExclusionHint.sound (.witnessedFan (.next ([3150000000000, -9000000000000], [225000000000,
      9000000000000]) (some (5, 7, 4)) (some (7, 7, 4)) (.next ([3000000000000], [600000000000])
      (some (7, 7, 4)) (some (7, 7, 4)) (.next ([3150000000000, -9000000000000], [675000000000,
      9000000000000]) (some (7, 7, 4)) (some (7, 7, 4)) (.next ([3000000000000], [900000000000])
      (some (7, 7, 4)) (some (7, 7, 4)) (.next ([1650000000000, -9000000000000], [600000000000])
      (some (7, 7, 4)) (some (7, 7, 4)) (.next ([1650000000000, -9000000000000], [900000000000])
      (some (7, 7, 4)) (some (7, 7, 4)) (.next ([3900000000000], [2925000000000]) (some (7, 7, 4))
      (some (7, 7, 4)) (.next ([2475000000000, 9000000000000], [2025000000000, -9000000000000])
      (some (7, 2, 4)) (some (7, 2, 4)) (.next ([1350000000000, 9000000000000], [1350000000000,
      9000000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([4500000000000], [4800000000000])
      (some (7, 2, 4)) (some (7, 2, 4)) (.next ([4500000000000], [5250000000000]) (some (7, 2, 4))
      (some (7, 2, 4)) (.next ([900000000000], [1875000000000]) (some (7, 2, 4)) (some (7, 2, 5))
      (.next ([900000000000], [2325000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next
      ([1125000000000], [3375000000000]) (some (7, 2, 5)) (some (7, 2, 5)) (.next ([600000000000],
      [1875000000000]) (some (7, 2, 5)) (some (7, 2, 5)) fan31Owner3Part0)))))))))))))))) (den :=
      9000000000000) (fuel := 12) (by decide +kernel) 0 1 100 (by decide +kernel)
  certify_fan

theorem excluded31_4 : ExcludedOn (model31.B 4 ++ [step31.q]) 9000000000000 (model31.caps 4)
    (model31.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 4) (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => rfl

theorem excluded31_5 : ExcludedOn (model31.B 5 ++ [step31.q]) 9000000000000 (model31.caps 5)
    (model31.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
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
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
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

end Sext150000160000
end ConwaySoifer.Simplified.Certificates
