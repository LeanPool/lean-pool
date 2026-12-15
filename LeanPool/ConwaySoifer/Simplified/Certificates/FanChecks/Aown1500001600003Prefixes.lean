/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1500001600003
public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown150000160000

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
namespace Aown150000160000

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded30_4
    (tail0 :
      fan30Owner4Part0.check (model30.B 4 ++ [step30.q]) 9000000000000
      (model30.caps 4) 0 1 100 12
      ([1350000000000, 9000000000000], [1350000000000, 9000000000000]) = true)
    : ExclusionHint.check (model30.B 4 ++ [step30.q]) 9000000000000
      (model30.caps 4) (model30.ord 4) 12
      (.witnessedFan witnessForExcluded30Owner4) 0 1 100 = true := by
  delta witnessForExcluded30Owner4
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded29_0
    (tail0 :
      fan29Owner0Part3.check (model29.B 0 ++ [step29.q]) 9000000000000
      (model29.caps 0) 0 485 95100 12
      ([2250000000000], [45000000000]) = true)
    (tail1 :
      fan29Owner0Part7.check (model29.B 0 ++ [step29.q]) 9000000000000
      (model29.caps 0) 485 951 95100 12
      ([6156000000000, 5040000000000], [972000000000, -2520000000000]) = true)
    : ExclusionHint.check (model29.B 0 ++ [step29.q]) 9000000000000
      (model29.caps 0) (model29.ord 0) 12
      (.split (0) (485) (951) (95100) (.witnessedFan (.next ([4275000000000],
      [45000000000]) (some (7, 2, 11)) (some (8, 2, 11)) (.next ([5400000000000], [75000000000])
      (some (8, 2, 11)) (some (8, 2, 11)) (.next ([2250000000000], [45000000000]) (some (8, 2, 11))
      (some (8, 2, 11)) fan29Owner0Part3)))) (.witnessedFan (.next ([4275000000000], [45000000000])
      (some (7, 2, 11)) (some (8, 2, 11)) (.next ([5400000000000], [75000000000]) (some (8, 2, 11))
      (some (8, 2, 11)) (.next ([2250000000000], [45000000000]) (some (8, 2, 11)) (some (8, 2, 11))
      (.next ([3375000000000], [75000000000]) (some (8, 2, 11)) (some (9, 2, 11)) (.next
      ([6756000000000, 5040000000000], [192000000000, -2520000000000]) (some (9, 2, 11)) (some (9,
      2, 11)) (.next ([1125000000000], [30000000000]) (some (9, 2, 11)) (some (9, 2, 11)) (.next
      ([6750000000000], [270000000000]) (some (9, 2, 11)) (some (10, 2, 11)) (.next ([1056000000000,
      5040000000000], [72000000000, -2520000000000]) (some (10, 2, 11)) (some (10, 2, 11)) (.next
      ([6855000000000], [1020000000000]) (some (10, 2, 11)) (some (10, 2, 11)) (.next
      ([6378000000000, 2520000000000], [948000000000, 2520000000000]) (some (10, 2, 11)) (some (10,
      2, 11)) (.next ([6156000000000, 5040000000000], [972000000000, -2520000000000]) (some (10, 2,
      11)) (some (10, 2, 11)) fan29Owner0Part7))))))))))))) 0 1 100 = true := by
  simp only [ExclusionHint.check, FanWitness.check,
    tail0, tail1,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded28_0
    (tail0 :
      fan28Owner0Part2.check (model28.B 0 ++ [step28.q]) 9000000000000
      (model28.caps 0) 0 1 100 12
      ([5700000000000], [1800000000000]) = true)
    : ExclusionHint.check (model28.B 0 ++ [step28.q]) 9000000000000
      (model28.caps 0) (model28.ord 0) 12
      (.witnessedFan witnessForExcluded28Owner0) 0 1 100 = true := by
  delta witnessForExcluded28Owner0
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded27_0
    (tail0 :
      fan27Owner0Part2.check (model27.B 0 ++ [step27.q]) 9000000000000
      (model27.caps 0) 0 1 100 12
      ([7275000000000], [1725000000000]) = true)
    : ExclusionHint.check (model27.B 0 ++ [step27.q]) 9000000000000
      (model27.caps 0) (model27.ord 0) 12
      (.witnessedFan witnessForExcluded27Owner0) 0 1 100 = true := by
  delta witnessForExcluded27Owner0
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded26_0
    (tail0 :
      fan26Owner0Part3.check (model26.B 0 ++ [step26.q]) 9000000000000
      (model26.caps 0) 0 1 100 12
      ([2250000000000], [45000000000]) = true)
    : ExclusionHint.check (model26.B 0 ++ [step26.q]) 9000000000000
      (model26.caps 0) (model26.ord 0) 12
      (.witnessedFan witnessForExcluded26Owner0) 0 1 100 = true := by
  delta witnessForExcluded26Owner0
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded24_4
    (tail0 :
      fan24Owner4Part0.check (model24.B 4 ++ [step24.q]) 9000000000000
      (model24.caps 4) 0 1 100 12
      ([4875000000000], [3450000000000, -9000000000000]) = true)
    : ExclusionHint.check (model24.B 4 ++ [step24.q]) 9000000000000
      (model24.caps 4) (model24.ord 4) 12
      (.witnessedFan witnessForExcluded24Owner4) 0 1 100 = true := by
  delta witnessForExcluded24Owner4
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

/-- Combine the checked fan tail or tails with the preceding sectors. -/
theorem checkedReplayFanForExcluded24_0
    (tail0 :
      fan24Owner0Part3.check (model24.B 0 ++ [step24.q]) 9000000000000
      (model24.caps 0) 0 1 100 12
      ([4275000000000], [45000000000]) = true)
    : ExclusionHint.check (model24.B 0 ++ [step24.q]) 9000000000000
      (model24.caps 0) (model24.ord 0) 12
      (.witnessedFan witnessForExcluded24Owner0) 0 1 100 = true := by
  delta witnessForExcluded24Owner0
  simp only [ExclusionHint.check, FanWitness.check,
    tail0,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide

end Aown150000160000
end ConwaySoifer.Simplified.Certificates
