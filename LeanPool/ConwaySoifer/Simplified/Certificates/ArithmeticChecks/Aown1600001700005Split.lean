/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700005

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

namespace ConwaySoifer.Simplified.Certificates.Aown160000170000

open ConwaySoifer.Certificates

/-- Exact witnesses for the interval subdivision at this checkpoint. -/
@[expose] def splitWitness44Owner2 : ExclusionHint :=
    (.split (0) (287) (558) (55800) (.split (0) (4464) (10619) (2064600)
      (.witnessedFan (.next ([435000000000, -9000000000000], [0, 9000000000000]) (some (0, 7, 3))
      (some (0, 7, 4)) (.next ([7875000000000, 0], [480000000000, 9000000000000]) (some (0, 7, 4))
      (some (0, 7, 4)) (.next ([7605000000000, 0], [960000000000, 9000000000000]) (some (0, 7, 4))
      (some (0, 7, 4)) (.next ([7560000000000, 0], [1005000000000, 9000000000000]) (some (0, 7, 4))
      (some (0, 7, 4)) (.next ([7560000000000, -9000000000000], [1440000000000, 9000000000000])
      (some (0, 7, 4)) (some (0, 7, 4)) (.next ([1395000000000], [270000000000]) (some (0, 7, 4))
      (some (0, 7, 4)) (.next ([1185000000000, -9000000000000], [255000000000, 9000000000000]) (some
      (0, 7, 4)) (some (0, 7, 4)) (.next ([5790000000000, 0], [1440000000000, 9000000000000]) (some
      (0, 7, 4)) (some (0, 7, 4)) (.next ([6435000000000], [1665000000000]) (some (0, 7, 4)) (some
      (0, 7, 4)) (.next ([5040000000000], [1395000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next
      ([6165000000000], [2145000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      fan44Owner2Part1)))))))))))) (.split (4464) (7533) (10619) (2064600) (.witnessedFan (.next
      ([6480000000000, 0], [210000000000, 9000000000000]) (some (0, 7, 3)) (some (0, 7, 4)) (.next
      ([435000000000, -9000000000000], [0, 9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
      ([7605000000000, 0], [960000000000, 9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
      ([7560000000000, 0], [1005000000000, 9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
      ([435000000000, -9000000000000], [45000000000, 9000000000000]) (some (0, 7, 4)) (some (0, 7,
      4)) (.next ([1395000000000], [270000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next
      ([7560000000000, -9000000000000], [1440000000000, 9000000000000]) (some (0, 7, 4)) (some (0,
      7, 4)) (.next ([1185000000000, -9000000000000], [255000000000, 9000000000000]) (some (0, 7,
      4)) (some (0, 7, 4)) (.next ([5790000000000, 0], [1440000000000, 9000000000000]) (some (0, 7,
      4)) (some (0, 7, 4)) (.next ([6435000000000], [1665000000000]) (some (0, 7, 4)) (some (0, 7,
      4)) (.next ([5040000000000], [1395000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      fan44Owner2Part3)))))))))))) (.witnessedFan (.next ([6480000000000, 0], [210000000000,
      9000000000000]) (some (0, 7, 3)) (some (0, 7, 4)) (.next ([7875000000000, 0], [480000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([435000000000, -9000000000000], [0,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([7605000000000, 0], [960000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([7560000000000, 0], [1005000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([1395000000000], [270000000000])
      (some (0, 7, 4)) (some (0, 7, 4)) (.next ([7560000000000, -9000000000000], [1440000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([5790000000000, 0], [1440000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([6435000000000], [1665000000000])
      (some (0, 7, 4)) (some (0, 7, 4)) (.next ([5040000000000], [1395000000000]) (some (0, 2, 4))
      (some (0, 2, 4)) (.next ([6165000000000], [2145000000000]) (some (0, 2, 4)) (some (0, 2, 4))
      fan44Owner2Part5)))))))))))))) (.witnessedFan (.next ([6480000000000, 0], [210000000000,
      9000000000000]) (some (0, 7, 3)) (some (0, 7, 4)) (.next ([7875000000000, 0], [480000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([7605000000000, 0], [960000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) fan44Owner2Part7)))))

/-- Verify the split exclusion by assembling the checked subintervals. -/
theorem checkedSplit44_2
    (tail0 :
    fan44Owner2Part1.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 0 4464 2064600 12
      ([6165000000000], [2145000000000]) = true)
    (tail1 :
    fan44Owner2Part3.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 4464 7533 2064600 12
      ([5040000000000], [1395000000000]) = true)
    (tail2 :
    fan44Owner2Part5.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 7533 10619 2064600 12
      ([6165000000000], [2145000000000]) = true)
    (tail3 :
    fan44Owner2Part7.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 287 558 55800 12
      ([7605000000000, 0], [960000000000, 9000000000000]) = true) :
    ExclusionHint.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) (model44.ord 2) 12 splitWitness44Owner2 0 1 100 = true := by
  delta splitWitness44Owner2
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

end ConwaySoifer.Simplified.Certificates.Aown160000170000
