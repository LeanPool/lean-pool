/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint2500002600001

/-! Check the two fan certificates for a split interval. -/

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

public section

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sint250000260000

/-- Reassemble the exclusion check from its two verified subintervals. -/
theorem checkedReplaySplitForExcluded15_4 :
    ExclusionHint.check
      (model15.B 4 ++ [step15.q])
      9000000000000
      (model15.caps 4)
      (model15.ord 4)
      12
      (.split (0) (1) (3) (300) (.witnessedFan (.next ([630000000000],
      [45000000000]) (some (7, 0, 2)) (some (7, 1, 2)) (.next ([4050000000000], [495000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([3825000000000], [750000000000]) (some (7, 1, 2))
      (some (7, 1, 2)) (.next ([375000000000], [75000000000]) (some (7, 1, 2)) (some (7, 1, 2))
      (.next ([2580000000000], [720000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next
      ([2325000000000], [750000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([3375000000000],
      [1125000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1950000000000], [675000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([3825000000000, 0], [1500000000000, 9000000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([3375000000000, -9000000000000], [2250000000000,
      9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([5130000000000], [4545000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([4875000000000], [4575000000000]) (some (7, 1, 2))
      (some (7, 1, 2)) (.next ([2250000000000, 9000000000000], [2250000000000, 9000000000000]) (some
      (7, 1, 2)) (some (7, 1, 2)) (.next ([750000000000], [825000000000, -9000000000000]) (some (7,
      1, 2)) (some (7, 1, 2)) (.next ([1755000000000, 9000000000000], [2295000000000,
      -9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([2550000000000], [3825000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1500000000000, 9000000000000], [2325000000000,
      -9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1575000000000, -9000000000000],
      [3000000000000, 9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1125000000000,
      -9000000000000], [3375000000000, 9000000000000]) (some (7, 1, 2)) (some (7, 1, 2))
      fan15Owner4Part0)))))))))))))))))))) (.witnessedFan (.next ([630000000000], [45000000000])
      (some (7, 0, 2)) (some (7, 1, 2)) (.next ([4050000000000], [495000000000]) (some (7, 1, 2))
      (some (7, 1, 2)) (.next ([3825000000000], [750000000000]) (some (7, 1, 2)) (some (7, 1, 2))
      (.next ([375000000000], [75000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next
      ([2580000000000], [720000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([2325000000000],
      [750000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([3375000000000], [1125000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1950000000000], [675000000000]) (some (7, 1, 2))
      (some (7, 1, 2)) (.next ([3825000000000, 0], [1500000000000, 9000000000000]) (some (7, 1, 2))
      (some (7, 1, 2)) (.next ([3375000000000, -9000000000000], [2250000000000, 9000000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([5130000000000], [4545000000000]) (some (7, 1, 2))
      (some (7, 1, 2)) (.next ([4875000000000], [4575000000000]) (some (7, 1, 2)) (some (7, 1, 2))
      (.next ([2250000000000, 9000000000000], [2250000000000, 9000000000000]) (some (7, 1, 2)) (some
      (7, 1, 2)) (.next ([1755000000000, 9000000000000], [2295000000000, -9000000000000]) (some (7,
      1, 2)) (some (7, 1, 2)) (.next ([1500000000000, 9000000000000], [2325000000000,
      -9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([2550000000000], [3825000000000])
      (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1800000000000, -9000000000000], [2745000000000,
      9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1125000000000, 9000000000000],
      [2250000000000, -9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next ([1575000000000,
      -9000000000000], [3000000000000, 9000000000000]) (some (7, 1, 2)) (some (7, 1, 2)) (.next
      ([1125000000000, -9000000000000], [3375000000000, 9000000000000]) (some (7, 1, 2)) (some (7,
      1, 2)) (.next ([750000000000], [3075000000000]) (some (7, 1, 2)) (some (7, 1, 2))
      fan15Owner4Part1)))))))))))))))))))))))
      0
      1
      100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end Sint250000260000
end ConwaySoifer.Simplified.Certificates
