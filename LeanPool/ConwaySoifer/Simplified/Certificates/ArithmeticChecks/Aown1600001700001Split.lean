/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700001

/-! Verify the interval split from its checked fan tails. -/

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

namespace ConwaySoifer.Simplified.Certificates.Aown160000170000

open ConwaySoifer.Certificates

/-- Exact witnesses for the interval subdivision at this checkpoint. -/
@[expose] def splitWitness15Owner0 : ExclusionHint :=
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
      (some (10, 3, 10)) (some (10, 3, 10)) fan15Owner0Part5)))))))))))))))))))

/-- Verify the split exclusion by assembling the checked subintervals. -/
theorem checkedSplit15_0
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
      ([660000000000], [780000000000]) = true) :
    ExclusionHint.check (model15.B 0 ++ [step15.q]) 9000000000000
      (model15.caps 0) (model15.ord 0) 12 splitWitness15Owner0 0 1 100 = true := by
  delta splitWitness15Owner0
  refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
  · refine split_check_of_checks (by decide) (by decide) (by decide) ?_ ?_
    · simp only [ExclusionHint.check, FanWitness.check, tail0,
        Bool.and_eq_true, and_true]
      repeat' apply And.intro
      all_goals decide
    · simp only [ExclusionHint.check, FanWitness.check, tail1,
        Bool.and_eq_true, and_true]
      repeat' apply And.intro
      all_goals decide
  · simp only [ExclusionHint.check, FanWitness.check, tail2,
      Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals decide

end ConwaySoifer.Simplified.Certificates.Aown160000170000
