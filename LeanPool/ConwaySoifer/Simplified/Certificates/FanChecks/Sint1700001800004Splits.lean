/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint170000180000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint1700001800004SplitTails

/-! Separate kernel checks for the two sides of a split interval. -/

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
namespace Sint170000180000

/-- Reassemble the exclusion from its checked subintervals. -/
theorem checkedWitnessForExcluded32_6 :
    ExclusionHint.check (model32.B 6 ++ [step32.q]) 9000000000000
      (model32.caps 6) (model32.ord 6) 12
      (.split (0) (61) (120) (12000) (.witnessedFan (.next ([6990000000000],
      [510000000000]) (some (6, 1, 3)) (some (6, 1, 4)) (.next ([5460000000000, -9000000000000],
      [510000000000]) (some (6, 1, 4)) (some (6, 1, 4)) (.next ([3165000000000], [405000000000,
      9000000000000]) (some (6, 1, 4)) (some (6, 1, 6)) (.next ([2880000000000], [495000000000])
      (some (6, 1, 6)) (some (6, 1, 6)) (.next ([2865000000000], [510000000000]) (some (6, 1, 6))
      (some (6, 1, 6)) (.next ([1125000000000, 0], [510000000000, -9000000000000]) (some (6, 1, 6))
      (some (6, 1, 6)) (.next ([1530000000000, 9000000000000], [1530000000000, 9000000000000]) (some
      (6, 1, 6)) (some (6, 2, 6)) fan32Owner6Part0)))))))) (.witnessedFan (.next ([6990000000000],
      [510000000000]) (some (6, 1, 3)) (some (6, 1, 4)) (.next ([5460000000000, -9000000000000],
      [510000000000]) (some (6, 1, 4)) (some (6, 1, 4)) (.next ([1545000000000], [210000000000])
      (some (6, 1, 4)) (some (6, 1, 6)) (.next ([1530000000000], [210000000000]) (some (6, 1, 6))
      (some (6, 1, 6)) (.next ([3165000000000], [405000000000, 9000000000000]) (some (6, 1, 6))
      (some (6, 1, 6)) fan32Owner6Part1)))))))
      0 1 100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end Sint170000180000
end ConwaySoifer.Simplified.Certificates
