/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint340000350000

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
namespace Sint340000350000

/-- Reassemble the exclusion from its checked subintervals. -/
theorem checkedWitnessForExcluded19_5 :
    ExclusionHint.check (model19.B 5 ++ [step19.q]) 9000000000000
      (model19.caps 5) (model19.ord 5) 12
      (.split (0) (1) (4) (400) (.witnessedFan (.next ([3750000000000],
      [405000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([5760000000000, 0], [1050000000000,
      9000000000000]) (some (3, 1, 2)) (some (4, 1, 2)) (.next ([2010000000000, 0], [690000000000,
      -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([3105000000000, -9000000000000],
      [3060000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([3060000000000,
      9000000000000], [3060000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 3)) (.next
      ([3060000000000, 9000000000000], [3105000000000, -9000000000000]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([2010000000000], [3750000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0,
      0], [3060000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-405000000000],
      [4155000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-1050000000000, -9000000000000],
      [6810000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-690000000000,
      9000000000000], [2700000000000, -9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-3060000000000, -9000000000000], [6165000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-3060000000000, -9000000000000], [6120000000000, 18000000000000]) (some (0, 2, 3)) (some (0,
      2, 3)) (.next ([-3105000000000, 9000000000000], [6165000000000, 0]) (some (0, 2, 3)) (some (0,
      2, 3)) (.next ([-3750000000000], [5760000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal
      (some (0, 2, 3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))))))))) (.witnessedFan (.next
      ([3750000000000], [405000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([5760000000000,
      0], [1050000000000, 9000000000000]) (some (3, 1, 2)) (some (4, 1, 2)) (.next ([2010000000000,
      0], [690000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([3060000000000,
      9000000000000], [3105000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next
      ([3060000000000, 9000000000000], [3060000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1,
      2)) (.next ([3105000000000, -9000000000000], [3060000000000, 9000000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([2010000000000], [3750000000000]) (some (4, 1, 2)) (some (4, 1, 3))
      (.next ([0, 0], [3060000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([-405000000000], [4155000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-1050000000000,
      -9000000000000], [6810000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next
      ([-690000000000, 9000000000000], [2700000000000, -9000000000000]) (some (4, 2, 3)) (some (4,
      2, 3)) (.next ([-3105000000000, 9000000000000], [6165000000000, 0]) (some (0, 2, 3)) (some (0,
      2, 3)) (.next ([-3060000000000, -9000000000000], [6120000000000, 18000000000000]) (some (0, 2,
      3)) (some (0, 2, 3)) (.next ([-3060000000000, -9000000000000], [6165000000000]) (some (0, 2,
      3)) (some (0, 2, 3)) (.next ([-3750000000000], [5760000000000]) (some (0, 2, 3)) (some (0, 2,
      3)) (.terminal (some (0, 2, 3)) (some (0, 2, 3)) (some (0, 2, 3))))))))))))))))))))
      0 1 100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

/-- Reassemble the exclusion from its checked subintervals. -/
theorem checkedWitnessForExcluded20_5 :
    ExclusionHint.check (model20.B 5 ++ [step20.q]) 9000000000000
      (model20.caps 5) (model20.ord 5) 12
      (.split (0) (1) (4) (400) (.witnessedFan (.next ([3492000000000],
      [3000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([3105000000000, -9000000000000],
      [3060000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([3060000000000,
      9000000000000], [3060000000000, 9000000000000]) (some (4, 1, 2)) (some (4, 1, 3)) (.next
      ([3060000000000, 9000000000000], [3105000000000, -9000000000000]) (some (4, 1, 3)) (some (4,
      1, 3)) (.next ([327000000000], [2673000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([432000000000, -9000000000000], [6060000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1,
      3)) (.next ([60000000000, 9000000000000], [3432000000000, -9000000000000]) (some (4, 1, 3))
      (some (4, 1, 3)) (.next ([0, 0], [3060000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([-3000000000000], [6492000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next
      ([-3060000000000, -9000000000000], [6165000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-3060000000000, -9000000000000], [6120000000000, 18000000000000]) (some (0, 2, 3)) (some (0,
      2, 3)) (.next ([-3105000000000, 9000000000000], [6165000000000, 0]) (some (0, 2, 3)) (some (0,
      2, 3)) (.next ([-2673000000000], [3000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-6060000000000, -9000000000000], [6492000000000]) (some (0, 2, 3)) (some (0, 2, 4)) (.next
      ([-3432000000000, 9000000000000], [3492000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4))
      (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4))))))))))))))))))) (.witnessedFan
      (.next ([3492000000000], [3000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([3060000000000, 9000000000000], [3105000000000, -9000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.next ([3060000000000, 9000000000000], [3060000000000, 9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.next ([3105000000000, -9000000000000], [3060000000000, 9000000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([327000000000], [2673000000000]) (some (4, 1, 2))
      (some (4, 1, 3)) (.next ([432000000000, -9000000000000], [6060000000000, 9000000000000]) (some
      (4, 1, 3)) (some (4, 1, 3)) (.next ([60000000000, 9000000000000], [3432000000000,
      -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0, 0], [3060000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-3000000000000], [6492000000000])
      (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3105000000000, 9000000000000], [6165000000000, 0])
      (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-3060000000000, -9000000000000], [6120000000000,
      18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-3060000000000, -9000000000000],
      [6165000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2673000000000], [3000000000000])
      (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-6060000000000, -9000000000000], [6492000000000])
      (some (0, 2, 3)) (some (0, 2, 4)) (.next ([-3432000000000, 9000000000000], [3492000000000, 0])
      (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2,
      4))))))))))))))))))))
      0 1 100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end Sint340000350000
end ConwaySoifer.Simplified.Certificates
