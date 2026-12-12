/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint140000150000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint1400001500002SplitTails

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
namespace Sint140000150000

/-- Reassemble the exclusion from its checked subintervals. -/
theorem checkedWitnessForExcluded18_4 :
    ExclusionHint.check (model18.B 4 ++ [step18.q]) 9000000000000
      (model18.caps 4) (model18.ord 4) 12
      (.split (0) (287) (726) (72600) (.witnessedFan (.next ([3780000000000,
      0], [135000000000, 9000000000000]) (some (3, 0, 5)) (some (3, 1, 5)) fan18Owner4Part0))
      (.witnessedFan (.next ([3780000000000, 0], [135000000000, 9000000000000]) (some (3, 0, 5))
      (some (3, 1, 5)) (.next ([7590000000000, 9000000000000], [990000000000, -9000000000000]) (some
      (3, 1, 5)) (some (3, 1, 5)) (.next ([2625000000000], [840000000000]) (some (3, 1, 5)) (some
      (3, 1, 5)) fan18Owner4Part1)))))
      0 1 100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end Sint140000150000
end ConwaySoifer.Simplified.Certificates
