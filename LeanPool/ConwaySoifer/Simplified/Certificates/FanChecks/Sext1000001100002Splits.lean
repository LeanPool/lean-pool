/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext100000110000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext1000001100002SplitTails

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
namespace Sext100000110000

/-- Reassemble the exclusion from its checked subintervals. -/
theorem checkedWitnessForExcluded21_5 :
    ExclusionHint.check (model21.B 5 ++ [step21.q]) 9000000000000
      (model21.caps 5) (model21.ord 5) 12
      (.split (0) (1) (2) (200) (.witnessedFan (.next ([5100000000000],
      [2625000000000]) (some (5, 0, 2)) (some (5, 1, 2)) (.next ([5175000000000], [2700000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([5175000000000, 9000000000000], [2925000000000,
      -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([4275000000000], [3825000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([75000000000], [75000000000]) (some (3, 1, 2)) (some
      (3, 1, 2)) (.next ([375000000000], [825000000000]) (some (3, 1, 2)) (some (4, 1, 2)) (.next
      ([855000000000], [2970000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([225000000000],
      [900000000000]) (some (4, 1, 2)) (some (4, 1, 5)) (.next ([1200000000000], [6870000000000])
      (some (4, 1, 5)) (some (4, 1, 5)) (.next ([1125000000000], [7020000000000]) (some (4, 1, 5))
      (some (4, 1, 5)) (.next ([900000000000, 9000000000000], [7245000000000, 0]) (some (4, 1, 5))
      (some (4, 1, 5)) (.next ([0, 0], [900000000000, 9000000000000]) (some (4, 1, 5)) (some (4, 1,
      5)) (.next ([-2625000000000], [7725000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next
      ([-2700000000000], [7875000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-2925000000000,
      9000000000000], [8100000000000, 0]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-3825000000000], [8100000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-75000000000],
      [150000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-825000000000], [1200000000000])
      (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-2970000000000], [3825000000000]) (some (0, 2, 5))
      (some (0, 2, 5)) (.next ([-900000000000], [1125000000000]) (some (0, 2, 5)) (some (0, 2, 5))
      (.next ([-6870000000000], [8070000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-7020000000000], [8145000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next ([-7245000000000,
      0], [8145000000000, 9000000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.terminal (some (0, 2,
      5)) (some (0, 2, 5)) (some (0, 2, 5))))))))))))))))))))))))))) (.witnessedFan (.next
      ([5100000000000], [2625000000000]) (some (5, 0, 2)) (some (5, 1, 2)) fan21Owner5Part0)))
      0 1 100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end Sext100000110000
end ConwaySoifer.Simplified.Certificates
