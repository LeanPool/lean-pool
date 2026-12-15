/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700001
public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000

/-! Assembly of checked fan prefixes and their verified tails. -/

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
namespace Aown160000170000

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded15_0
    (tail0 :
      fan15Owner0Part1.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 0 740624 318861100 12
      ([2193600000000, -2490000000000], [2329800000000, 4980000000000]) = true)
    (tail1 :
      fan15Owner0Part3.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 740624 2083888 318861100 12
      ([796800000000, 4980000000000], [1041600000000, -2490000000000]) = true)
    (tail2 :
      fan15Owner0Part5.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) 2224 3403 340300 12
      ([660000000000], [780000000000]) = true)
    : ExclusionHint.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) (model15.ord 0) 12
      (.split (0) (2224) (3403) (340300) (.split (0) (740624) (2083888)
      (318861100) (.witnessedFan (.next ([2592000000000], [93000000000]) (some (10, 2, 10)) (some
      (10, 2, 10)) (.next ([1838400000000, 2490000000000], [398400000000, 2490000000000]) (some (10,
      2, 10)) (some (10, 2, 10)) (.next ([3252000000000], [873000000000]) (some (10, 2, 10)) (some
      (10, 2, 10)) (.next ([796800000000, 4980000000000], [261600000000, -2490000000000]) (some (10,
      2, 10)) (some (10, 2, 10)) (.next ([3388800000000, 4980000000000], [1134600000000,
      -2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([1058400000000, 2490000000000],
      [398400000000, 2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([1440000000000],
      [660000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([3252000000000],
      [1533000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([261600000000, -2490000000000],
      [136800000000, 4980000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([2990400000000,
      2490000000000], [1931400000000, 2490000000000]) (some (10, 2, 10)) (some (10, 3, 10)) (.next
      ([1041600000000, -2490000000000], [796800000000, 4980000000000]) (some (10, 3, 10)) (some (10,
      3, 10)) (.next ([2592000000000], [2193000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next
      ([780000000000], [660000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([398400000000,
      2490000000000], [398400000000, 2490000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next
      ([2193600000000, -2490000000000], [2329800000000, 4980000000000]) (some (10, 3, 10)) (some
      (10, 3, 10)) fan15Owner0Part1)))))))))))))))) (.witnessedFan (.next ([2592000000000],
      [93000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([1838400000000, 2490000000000],
      [398400000000, 2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([3252000000000],
      [873000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([796800000000, 4980000000000],
      [261600000000, -2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([3388800000000,
      4980000000000], [1134600000000, -2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next
      ([1058400000000, 2490000000000], [398400000000, 2490000000000]) (some (10, 2, 10)) (some (10,
      2, 10)) (.next ([1440000000000], [660000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next
      ([3252000000000], [1533000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next
      ([261600000000, -2490000000000], [136800000000, 4980000000000]) (some (10, 2, 10)) (some (10,
      2, 10)) (.next ([1041600000000, -2490000000000], [796800000000, 4980000000000]) (some (10, 2,
      10)) (some (10, 3, 10)) (.next ([2592000000000], [2193000000000]) (some (10, 3, 10)) (some
      (10, 3, 10)) (.next ([780000000000], [660000000000]) (some (10, 3, 10)) (some (10, 3, 10))
      (.next ([398400000000, 2490000000000], [398400000000, 2490000000000]) (some (10, 3, 10)) (some
      (10, 3, 10)) (.next ([2193600000000, -2490000000000], [2329800000000, 4980000000000]) (some
      (10, 3, 10)) (some (10, 3, 10)) (.next ([1932000000000], [2193000000000]) (some (10, 3, 10))
      (some (10, 3, 10)) (.next ([660000000000], [780000000000]) (some (10, 3, 10)) (some (10, 3,
      10)) (.next ([796800000000, 4980000000000], [1041600000000, -2490000000000]) (some (10, 3,
      10)) (some (10, 3, 10)) fan15Owner0Part3))))))))))))))))))) (.witnessedFan (.next
      ([2592000000000], [93000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([1838400000000,
      2490000000000], [398400000000, 2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next
      ([3252000000000], [873000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next ([796800000000,
      4980000000000], [261600000000, -2490000000000]) (some (10, 2, 10)) (some (10, 2, 10)) (.next
      ([3388800000000, 4980000000000], [1134600000000, -2490000000000]) (some (10, 2, 10)) (some
      (10, 2, 10)) (.next ([1058400000000, 2490000000000], [398400000000, 2490000000000]) (some (10,
      2, 10)) (some (10, 2, 10)) (.next ([1440000000000], [660000000000]) (some (10, 2, 10)) (some
      (10, 2, 10)) (.next ([3252000000000], [1533000000000]) (some (10, 2, 10)) (some (10, 2, 10))
      (.next ([2990400000000, 2490000000000], [1931400000000, 2490000000000]) (some (10, 2, 10))
      (some (10, 2, 10)) (.next ([261600000000, -2490000000000], [136800000000, 4980000000000])
      (some (10, 2, 10)) (some (10, 2, 10)) (.next ([1041600000000, -2490000000000], [796800000000,
      4980000000000]) (some (10, 2, 10)) (some (10, 3, 10)) (.next ([2592000000000],
      [2193000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([780000000000], [660000000000])
      (some (10, 3, 10)) (some (10, 3, 10)) (.next ([398400000000, 2490000000000], [398400000000,
      2490000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([2193600000000, -2490000000000],
      [2329800000000, 4980000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([1932000000000],
      [2193000000000]) (some (10, 3, 10)) (some (10, 3, 10)) (.next ([660000000000], [780000000000])
      (some (10, 3, 10)) (some (10, 3, 10)) fan15Owner0Part5))))))))))))))))))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0, tail1, tail2,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded11_0
    (tail0 :
      fan11Owner0Part0.check (model11.B 0 ++ [step11.q]) 9000000000000
      (model11.caps 0) 0 1 100 12
      ([398400000000, 2490000000000], [1838400000000, 2490000000000]) = true)
    : ExclusionHint.check (model11.B 0 ++ [step11.q]) 9000000000000
      (model11.caps 0) (model11.ord 0) 12
      (.witnessedFan witnessForExcluded11Owner0) 0 1 100 = true := by
  delta witnessForExcluded11Owner0
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded8_0
    (tail0 :
      fan8Owner0Part0.check (model8.B 0 ++ [step8.q]) 9000000000000
      (model8.caps 0) 0 1 100 12
      ([261600000000, -2490000000000], [796800000000, 4980000000000]) = true)
    : ExclusionHint.check (model8.B 0 ++ [step8.q]) 9000000000000
      (model8.caps 0) (model8.ord 0) 12
      (.witnessedFan witnessForExcluded8Owner0) 0 1 100 = true := by
  delta witnessForExcluded8Owner0
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

end Aown160000170000
end ConwaySoifer.Simplified.Certificates
