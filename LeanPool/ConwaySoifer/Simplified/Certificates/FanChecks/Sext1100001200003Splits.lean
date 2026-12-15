/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext110000120000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sext1100001200003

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
namespace Sext110000120000

/-- Reassemble the exclusion from its checked subintervals. -/
theorem checkedWitnessForExcluded28_3 :
    ExclusionHint.check (model28.B 3 ++ [step28.q]) 9000000000000
      (model28.caps 3) (model28.ord 3) 12
      (.split (0) (206) (1107) (110700) (.witnessedFan (.next ([4260000000000,
      -9000000000000], [0, 9000000000000]) (some (4, 1, 2)) (some (6, 1, 2)) (.next ([4050000000000,
      -9000000000000], [90000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([3600000000000], [285000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([4875000000000],
      [660000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3480000000000], [495000000000])
      (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3885000000000, -9000000000000], [660000000000])
      (some (6, 1, 2)) (some (6, 1, 2)) (.next ([5250000000000], [2055000000000]) (some (6, 1, 2))
      (some (6, 1, 2)) (.next ([5040000000000], [2145000000000]) (some (6, 1, 2)) (some (6, 1, 2))
      (.next ([990000000000, 9000000000000], [990000000000, 9000000000000]) (some (6, 1, 2)) (some
      (6, 1, 2)) (.next ([90000000000], [120000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([1980000000000, 9000000000000], [3270000000000, -9000000000000]) (some (6, 1, 2)) (some (6,
      1, 3)) fan28Owner3Part0)))))))))))) (.witnessedFan (.next ([4260000000000, -9000000000000],
      [0, 9000000000000]) (some (4, 1, 2)) (some (6, 1, 2)) (.next ([4050000000000, -9000000000000],
      [90000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3600000000000],
      [285000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next ([4875000000000], [660000000000])
      (some (6, 1, 2)) (some (6, 1, 2)) (.next ([3480000000000], [495000000000]) (some (6, 1, 2))
      (some (6, 1, 2)) (.next ([3885000000000, -9000000000000], [660000000000]) (some (6, 1, 2))
      (some (6, 1, 2)) (.next ([5250000000000], [2055000000000]) (some (6, 1, 2)) (some (6, 1, 2))
      (.next ([5040000000000], [2145000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([990000000000, 9000000000000], [990000000000, 9000000000000]) (some (6, 1, 2)) (some (6, 1,
      2)) (.next ([90000000000], [120000000000]) (some (6, 1, 2)) (some (6, 1, 2)) (.next
      ([1980000000000, 9000000000000], [3270000000000, -9000000000000]) (some (6, 1, 2)) (some (6,
      1, 3)) fan28Owner3Part1))))))))))))) 0 1 100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end Sext110000120000
end ConwaySoifer.Simplified.Certificates
