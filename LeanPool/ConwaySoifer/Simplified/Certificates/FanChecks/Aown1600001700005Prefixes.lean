/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700005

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
theorem checkedReplayFanForExcluded46_0
    (tail0 :
      fan46Owner0Part1.check (model46.B 0 ++ [step46.q]) 9000000000000
      (model46.caps 0) 0 1 100 12
      ([4583400000000, 2490000000000], [1838400000000, 2490000000000]) = true)
    : ExclusionHint.check (model46.B 0 ++ [step46.q]) 9000000000000
      (model46.caps 0) (model46.ord 0) 12
      (.witnessedFan (.next ([7050000000000], [360000000000]) (some (8, 3, 6))
      (some (8, 3, 6)) (.next ([7200000000000], [375000000000]) (some (8, 3, 6)) (some (8, 3, 6))
      (.next ([7035000000000], [525000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
      ([7171800000000, 4980000000000], [786600000000, -2490000000000]) (some (8, 3, 6)) (some (8, 3,
      6)) (.next ([6788400000000, 2490000000000], [758400000000, 2490000000000]) (some (8, 3, 6))
      (some (8, 3, 6)) (.next ([4583400000000, 2490000000000], [643200000000, -4980000000000]) (some
      (8, 3, 6)) (some (8, 3, 6)) (.next ([6390000000000], [1020000000000]) (some (8, 3, 6)) (some
      (8, 3, 6)) (.next ([4845000000000], [780000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
      ([7035000000000], [1185000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([5991600000000,
      -2490000000000], [1156800000000, 4980000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
      ([3435000000000], [705000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([6773400000000,
      2490000000000], [1583400000000, 2490000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
      ([1673400000000, 2490000000000], [398400000000, 2490000000000]) (some (8, 3, 6)) (some (8, 3,
      6)) (.next ([4845000000000], [1440000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next
      ([5115000000000], [1635000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([6375000000000],
      [2460000000000]) (some (8, 3, 6)) (some (8, 3, 6)) (.next ([4583400000000, 2490000000000],
      [1838400000000, 2490000000000]) (some (8, 3, 6)) (some (8, 3, 6))
      fan46Owner0Part1)))))))))))))))))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded45_4
    (tail0 :
      fan45Owner4Part0.check (model45.B 4 ++ [step45.q]) 9000000000000
      (model45.caps 4) 0 1 100 12
      ([6375000000000], [915000000000]) = true)
    : ExclusionHint.check (model45.B 4 ++ [step45.q]) 9000000000000
      (model45.caps 4) (model45.ord 4) 12
      (.witnessedFan (.next ([7470000000000], [195000000000]) (some (3, 0, 5))
      (some (3, 1, 5)) (.next ([5250000000000], [480000000000]) (some (3, 1, 5)) (some (3, 1, 5))
      (.next ([6375000000000], [915000000000]) (some (3, 1, 5)) (some (3, 1, 5))
      fan45Owner4Part0)))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded45_0
    (tail0 :
      fan45Owner0Part1.check (model45.B 0 ++ [step45.q]) 9000000000000
      (model45.caps 0) 0 1 100 12
      ([6390000000000], [1695000000000]) = true)
    : ExclusionHint.check (model45.B 0 ++ [step45.q]) 9000000000000
      (model45.caps 0) (model45.ord 0) 12
      (.witnessedFan (.next ([7050000000000], [360000000000]) (some (8, 9, 6))
      (some (8, 9, 6)) (.next ([7200000000000], [375000000000]) (some (8, 9, 6)) (some (8, 9, 6))
      (.next ([7035000000000], [525000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next
      ([7171800000000, 4980000000000], [786600000000, -2490000000000]) (some (8, 9, 6)) (some (8, 9,
      6)) (.next ([6788400000000, 2490000000000], [758400000000, 2490000000000]) (some (8, 9, 6))
      (some (8, 9, 6)) (.next ([4583400000000, 2490000000000], [643200000000, -4980000000000]) (some
      (8, 9, 6)) (some (8, 9, 6)) (.next ([7710000000000], [1185000000000]) (some (8, 9, 6)) (some
      (8, 9, 6)) (.next ([6390000000000], [1020000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next
      ([4845000000000], [780000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next ([7035000000000],
      [1185000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next ([5991600000000, -2490000000000],
      [1156800000000, 4980000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next ([3435000000000],
      [705000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next ([6773400000000, 2490000000000],
      [1583400000000, 2490000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next ([5520000000000],
      [1440000000000]) (some (8, 9, 6)) (some (8, 9, 6)) (.next ([6390000000000], [1695000000000])
      (some (8, 9, 6)) (some (8, 9, 6)) fan45Owner0Part1)))))))))))))))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded44_3
    (tail0 :
      fan44Owner3Part0.check (model44.B 3 ++ [step44.q]) 9000000000000
      (model44.caps 3) 0 1 100 12
      ([7815000000000], [0, 9000000000000]) = true)
    : ExclusionHint.check (model44.B 3 ++ [step44.q]) 9000000000000
      (model44.caps 3) (model44.ord 3) 12
      (.witnessedFan (.next ([7815000000000], [0, 9000000000000]) (some (3, 0,
      5)) (some (4, 0, 5)) fan44Owner3Part0)) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded44_2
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
      ([7605000000000, 0], [960000000000, 9000000000000]) = true)
    : ExclusionHint.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) (model44.ord 2) 12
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
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) fan44Owner2Part7))))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0, tail1, tail2,
    tail3,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded43_3
    (tail0 :
      fan43Owner3Part0.check (model43.B 3 ++ [step43.q]) 9000000000000
      (model43.caps 3) 0 1 100 12
      ([5820000000000], [210000000000]) = true)
    : ExclusionHint.check (model43.B 3 ++ [step43.q]) 9000000000000
      (model43.caps 3) (model43.ord 3) 12
      (.witnessedFan (.next ([5820000000000], [210000000000]) (some (3, 0, 5))
      (some (4, 0, 5)) fan43Owner3Part0)) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded43_2
    (tail0 :
      fan43Owner2Part1.check (model43.B 2 ++ [step43.q]) 9000000000000
      (model43.caps 2) 0 1 100 12
      ([7875000000000, 0], [480000000000, 9000000000000]) = true)
    : ExclusionHint.check (model43.B 2 ++ [step43.q]) 9000000000000
      (model43.caps 2) (model43.ord 2) 12
      (.witnessedFan (.next ([3375000000000, -9000000000000], [0,
      9000000000000]) (some (0, 7, 3)) (some (0, 7, 4)) (.next ([6480000000000, 0], [210000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) (.next ([7875000000000, 0], [480000000000,
      9000000000000]) (some (0, 7, 4)) (some (0, 7, 4)) fan43Owner2Part1)))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded42_2
    (tail0 :
      fan42Owner2Part0.check (model42.B 2 ++ [step42.q]) 9000000000000
      (model42.caps 2) 0 1 100 12
      ([435000000000], [7125000000000]) = true)
    : ExclusionHint.check (model42.B 2 ++ [step42.q]) 9000000000000
      (model42.caps 2) (model42.ord 2) 12
      (.witnessedFan (.next ([6480000000000, 0], [210000000000,
      9000000000000]) (some (0, 7, 3)) (some (7, 7, 4)) (.next ([7875000000000, 0], [480000000000,
      9000000000000]) (some (7, 7, 4)) (some (7, 7, 4)) (.next ([7605000000000, 0], [960000000000,
      9000000000000]) (some (7, 7, 4)) (some (7, 7, 4)) (.next ([7560000000000, 0], [1005000000000,
      9000000000000]) (some (7, 7, 4)) (some (7, 7, 4)) (.next ([6480000000000], [1230000000000])
      (some (7, 7, 4)) (some (7, 7, 4)) (.next ([7875000000000], [1500000000000]) (some (7, 1, 4))
      (some (7, 1, 4)) (.next ([1395000000000], [270000000000]) (some (7, 1, 4)) (some (7, 1, 4))
      (.next ([5790000000000, 0], [1440000000000, 9000000000000]) (some (7, 1, 4)) (some (7, 2, 4))
      (.next ([7560000000000], [2025000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
      ([7560000000000, -9000000000000], [2460000000000, 0]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
      ([5790000000000], [2460000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([645000000000,
      -9000000000000], [315000000000, 9000000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
      ([1080000000000], [795000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([960000000000],
      [1125000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([540000000000], [690000000000])
      (some (7, 2, 4)) (some (7, 2, 4)) (.next ([210000000000], [270000000000]) (some (7, 2, 4))
      (some (7, 2, 4)) (.next ([210000000000], [315000000000]) (some (7, 2, 4)) (some (7, 2, 4))
      (.next ([480000000000], [1335000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next
      ([435000000000], [1335000000000]) (some (7, 2, 4)) (some (7, 2, 4)) (.next ([1230000000000],
      [5250000000000]) (some (7, 2, 4)) (some (7, 2, 5)) (.next ([960000000000], [6915000000000])
      (some (7, 2, 5)) (some (7, 2, 5)) (.next ([480000000000], [7125000000000]) (some (7, 2, 5))
      (some (7, 2, 5)) (.next ([435000000000], [7125000000000]) (some (7, 2, 5)) (some (7, 2, 5))
      fan42Owner2Part0)))))))))))))))))))))))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded42_0
    (tail0 :
      fan42Owner0Part1.check (model42.B 0 ++ [step42.q]) 9000000000000
      (model42.caps 0) 0 1 100 12
      ([796800000000, 4980000000000], [261600000000, -2490000000000]) = true)
    : ExclusionHint.check (model42.B 0 ++ [step42.q]) 9000000000000
      (model42.caps 0) (model42.ord 0) 12
      (.witnessedFan (.next ([8640000000000], [210000000000]) (some (8, 2, 5))
      (some (8, 2, 5)) (.next ([7050000000000], [360000000000]) (some (8, 2, 5)) (some (8, 2, 5))
      (.next ([4875000000000], [540000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next
      ([6788400000000, 2490000000000], [758400000000, 2490000000000]) (some (8, 2, 5)) (some (8, 2,
      5)) (.next ([5265000000000], [630000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next
      ([6390000000000], [1020000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next ([5991600000000,
      -2490000000000], [1156800000000, 4980000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next
      ([6938400000000, 2490000000000], [1663200000000, -4980000000000]) (some (8, 2, 5)) (some (8,
      2, 5)) (.next ([7200000000000], [1800000000000]) (some (8, 2, 5)) (some (8, 2, 5)) (.next
      ([7336800000000, 4980000000000], [2061600000000, -2490000000000]) (some (8, 2, 5)) (some (8,
      2, 5)) (.next ([796800000000, 4980000000000], [261600000000, -2490000000000]) (some (8, 2, 5))
      (some (8, 2, 5)) fan42Owner0Part1)))))))))))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

end Aown160000170000
end ConwaySoifer.Simplified.Certificates
