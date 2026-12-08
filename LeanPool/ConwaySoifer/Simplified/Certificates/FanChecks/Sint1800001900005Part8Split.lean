/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint1800001900005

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
namespace Sint180000190000

/-- Reassemble the exclusion check from its two verified subintervals. -/
theorem checkedReplaySplitForExcluded47_6 :
    ExclusionHint.check
      (model47.B 6 ++ [step47.q])
      9000000000000
      (model47.caps 6)
      (model47.ord 6)
      12
      (.split (0) (265) (933) (93300) (.witnessedFan (.next ([4320000000000],
      [15000000000]) (some (7, 1, 4)) (some (7, 2, 5)) fan47Owner6Part1)) (.witnessedFan (.next
      ([4320000000000], [15000000000]) (some (7, 1, 4)) (some (7, 2, 5)) fan47Owner6Part3)))
      0
      1
      100 = true := by
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

end Sint180000190000
end ConwaySoifer.Simplified.Certificates
