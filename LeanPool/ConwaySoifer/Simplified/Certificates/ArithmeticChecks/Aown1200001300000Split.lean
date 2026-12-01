/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown120000130000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1200001300000

/-! Verify the interval split from four checked fan tails. -/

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

namespace ConwaySoifer.Simplified.Certificates.Aown120000130000

open ConwaySoifer.Certificates

/-- Exact witnesses for the interval subdivision at this checkpoint. -/
@[expose] def splitWitness7Owner0 : ExclusionHint :=
    (.split (0) (2984) (3973) (397300) (.split (0) (3836) (116376)
      (15494700) (.witnessedFan (.next ([1393200000000, 2610000000000], [313200000000,
      2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([7018200000000, 2610000000000],
      [1668600000000, -5220000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([7331400000000,
      5220000000000], [1981800000000, -2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([6391800000000, -2610000000000], [1981800000000, -2610000000000]) (some (7, 1, 4)) (some (7,
      1, 4)) (.next ([626400000000, 5220000000000], [196800000000, -2610000000000]) (some (7, 1, 4))
      (some (7, 1, 4)) (.next ([6195000000000], [2295000000000]) (some (7, 1, 4)) (some (7, 1, 4))
      (.next ([7018200000000, 2610000000000], [2608200000000, 2610000000000]) (some (7, 1, 4)) (some
      (7, 1, 4)) (.next ([823200000000, 2610000000000], [313200000000, 2610000000000]) (some (7, 1,
      4)) (some (7, 1, 4)) (.next ([6705000000000], [2805000000000]) (some (7, 1, 4)) (some (7, 1,
      4)) (.next ([196800000000, -2610000000000], [116400000000, 5220000000000]) (some (7, 1, 4))
      (some (7, 1, 4)) (.next ([5625000000000], [3375000000000]) (some (7, 1, 4)) (some (7, 1, 4))
      (.next ([766800000000, -2610000000000], [626400000000, 5220000000000]) (some (7, 1, 4)) (some
      (7, 1, 7)) (.next ([570000000000], [510000000000]) (some (7, 1, 7)) (some (7, 1, 7)) (.next
      ([313200000000, 2610000000000], [313200000000, 2610000000000]) (some (7, 1, 7)) (some (7, 1,
      7)) (.next ([510000000000], [570000000000]) (some (7, 1, 7)) (some (7, 2, 7)) (.next
      ([626400000000, 5220000000000], [766800000000, -2610000000000]) (some (7, 2, 7)) (some (7, 2,
      7)) (.next ([116400000000, 5220000000000], [196800000000, -2610000000000]) (some (7, 2, 7))
      (some (7, 2, 7)) fan7Owner0Part0)))))))))))))))))) (.split (3836) (60106) (116376) (15494700)
      (.witnessedFan (.next ([1393200000000, 2610000000000], [313200000000, 2610000000000]) (some
      (7, 1, 4)) (some (7, 1, 4)) (.next ([7018200000000, 2610000000000], [1668600000000,
      -5220000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([7331400000000, 5220000000000],
      [1981800000000, -2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([626400000000,
      5220000000000], [196800000000, -2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([6195000000000], [2295000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([7018200000000,
      2610000000000], [2608200000000, 2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([823200000000, 2610000000000], [313200000000, 2610000000000]) (some (7, 1, 4)) (some (7, 1,
      4)) (.next ([6705000000000], [2805000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([5625000000000], [3375000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([196800000000,
      -2610000000000], [116400000000, 5220000000000]) (some (7, 1, 4)) (some (7, 1, 7)) (.next
      ([766800000000, -2610000000000], [626400000000, 5220000000000]) (some (7, 1, 7)) (some (7, 1,
      7)) (.next ([570000000000], [510000000000]) (some (7, 1, 7)) (some (7, 1, 7)) (.next
      ([313200000000, 2610000000000], [313200000000, 2610000000000]) (some (7, 1, 7)) (some (7, 1,
      7)) (.next ([510000000000], [570000000000]) (some (7, 1, 7)) (some (7, 2, 7)) (.next
      ([626400000000, 5220000000000], [766800000000, -2610000000000]) (some (7, 2, 7)) (some (7, 2,
      7)) fan7Owner0Part1)))))))))))))))) (.witnessedFan (.next ([1393200000000, 2610000000000],
      [313200000000, 2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([7331400000000,
      5220000000000], [1981800000000, -2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([626400000000, 5220000000000], [196800000000, -2610000000000]) (some (7, 1, 4)) (some (7, 1,
      4)) (.next ([6391800000000, -2610000000000], [1981800000000, -2610000000000]) (some (7, 1, 4))
      (some (7, 1, 4)) (.next ([6195000000000], [2295000000000]) (some (7, 1, 4)) (some (7, 1, 4))
      (.next ([7018200000000, 2610000000000], [2608200000000, 2610000000000]) (some (7, 1, 4)) (some
      (7, 1, 4)) (.next ([823200000000, 2610000000000], [313200000000, 2610000000000]) (some (7, 1,
      4)) (some (7, 1, 4)) (.next ([6705000000000], [2805000000000]) (some (7, 1, 4)) (some (7, 1,
      4)) (.next ([5625000000000], [3375000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([196800000000, -2610000000000], [116400000000, 5220000000000]) (some (7, 1, 4)) (some (7, 1,
      7)) (.next ([766800000000, -2610000000000], [626400000000, 5220000000000]) (some (7, 1, 7))
      (some (7, 1, 7)) (.next ([570000000000], [510000000000]) (some (7, 1, 7)) (some (7, 1, 7))
      (.next ([313200000000, 2610000000000], [313200000000, 2610000000000]) (some (7, 1, 7)) (some
      (7, 1, 7)) (.next ([510000000000], [570000000000]) (some (7, 1, 7)) (some (7, 2, 7)) (.next
      ([626400000000, 5220000000000], [766800000000, -2610000000000]) (some (7, 2, 7)) (some (7, 2,
      7)) fan7Owner0Part2)))))))))))))))))) (.witnessedFan (.next ([7018200000000, 2610000000000],
      [1668600000000, -5220000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([1393200000000,
      2610000000000], [313200000000, 2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next
      ([626400000000, 5220000000000], [196800000000, -2610000000000]) (some (7, 1, 4)) (some (7, 1,
      4)) (.next ([7331400000000, 5220000000000], [1981800000000, -2610000000000]) (some (7, 1, 4))
      (some (7, 1, 4)) (.next ([6391800000000, -2610000000000], [1981800000000, -2610000000000])
      (some (7, 1, 4)) (some (7, 1, 4)) (.next ([6195000000000], [2295000000000]) (some (7, 1, 4))
      (some (7, 1, 4)) (.next ([7018200000000, 2610000000000], [2608200000000, 2610000000000]) (some
      (7, 1, 4)) (some (7, 1, 4)) (.next ([823200000000, 2610000000000], [313200000000,
      2610000000000]) (some (7, 1, 4)) (some (7, 1, 4)) (.next ([6705000000000], [2805000000000])
      (some (7, 1, 4)) (some (7, 1, 4)) fan7Owner0Part3)))))))))))

/-- Verify the split exclusion by assembling the checked subintervals. -/
theorem checkedSplit7_0
    (tail0 :
    fan7Owner0Part0.check (model7.B 0 ++ [step7.q]) 9000000000000
      (model7.caps 0) 0 3836 15494700 12
      ([116400000000, 5220000000000], [196800000000, -2610000000000]) = true)
    (tail1 :
    fan7Owner0Part1.check (model7.B 0 ++ [step7.q]) 9000000000000
      (model7.caps 0) 3836 60106 15494700 12
      ([626400000000, 5220000000000], [766800000000, -2610000000000]) = true)
    (tail2 :
    fan7Owner0Part2.check (model7.B 0 ++ [step7.q]) 9000000000000
      (model7.caps 0) 60106 116376 15494700 12
      ([626400000000, 5220000000000], [766800000000, -2610000000000]) = true)
    (tail3 :
    fan7Owner0Part3.check (model7.B 0 ++ [step7.q]) 9000000000000
      (model7.caps 0) 2984 3973 397300 12
      ([6705000000000], [2805000000000]) = true) :
    ExclusionHint.check (model7.B 0 ++ [step7.q]) 9000000000000
      (model7.caps 0) (model7.ord 0) 12 splitWitness7Owner0 0 1 100 = true := by
  delta splitWitness7Owner0
  refine split_check_of_checks ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · refine split_check_of_checks ?_ ?_ ?_ ?_ ?_
    · decide
    · decide
    · decide
    · simp only [ExclusionHint.check, FanWitness.check, tail0,
        Bool.and_eq_true, and_true]
      repeat' apply And.intro
      all_goals decide
    · refine split_check_of_checks ?_ ?_ ?_ ?_ ?_
      · decide
      · decide
      · decide
      · simp only [ExclusionHint.check, FanWitness.check, tail1,
          Bool.and_eq_true, and_true]
        repeat' apply And.intro
        all_goals decide
      · simp only [ExclusionHint.check, FanWitness.check, tail2,
          Bool.and_eq_true, and_true]
        repeat' apply And.intro
        all_goals decide
  · simp only [ExclusionHint.check, FanWitness.check, tail3,
      Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals decide

end ConwaySoifer.Simplified.Certificates.Aown120000130000
