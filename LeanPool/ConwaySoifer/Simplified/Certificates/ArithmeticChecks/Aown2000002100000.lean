/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module


meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown2000002100000

/-! Verify pair witnesses and updates to mandatory point sets before replay. -/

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

namespace ConwaySoifer.Simplified.Certificates.Aown200000210000

open ConwaySoifer.Certificates

theorem checkedPair0_1 :
    pairCheck (model0.B 1 ++ [step0.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_2 :
    pairCheck (model0.B 2 ++ [step0.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_6 :
    pairCheck (model0.B 6 ++ [step0.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_7 :
    pairCheck (model0.B 7 ++ [step0.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair0_8 :
    pairCheck (model0.B 8 ++ [step0.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair0_9 :
    pairCheck (model0.B 9 ++ [step0.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints0 (owner : Fin 10) :
    (model0.insert step0).B owner = model1.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair1_1 :
    pairCheck (model1.B 1 ++ [step1.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_5 :
    pairCheck (model1.B 5 ++ [step1.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_6 :
    pairCheck (model1.B 6 ++ [step1.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_7 :
    pairCheck (model1.B 7 ++ [step1.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair1_8 :
    pairCheck (model1.B 8 ++ [step1.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair1_9 :
    pairCheck (model1.B 9 ++ [step1.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints1 (owner : Fin 10) :
    (model1.insert step1).B owner = model2.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair2_1 :
    pairCheck (model2.B 1 ++ [step2.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_2 :
    pairCheck (model2.B 2 ++ [step2.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_6 :
    pairCheck (model2.B 6 ++ [step2.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_7 :
    pairCheck (model2.B 7 ++ [step2.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair2_8 :
    pairCheck (model2.B 8 ++ [step2.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair2_9 :
    pairCheck (model2.B 9 ++ [step2.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints2 (owner : Fin 10) :
    (model2.insert step2).B owner = model3.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair3_1 :
    pairCheck (model3.B 1 ++ [step3.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_5 :
    pairCheck (model3.B 5 ++ [step3.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_6 :
    pairCheck (model3.B 6 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_7 :
    pairCheck (model3.B 7 ++ [step3.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair3_8 :
    pairCheck (model3.B 8 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair3_9 :
    pairCheck (model3.B 9 ++ [step3.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints3 (owner : Fin 10) :
    (model3.insert step3).B owner = model4.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair4_1 :
    pairCheck (model4.B 1 ++ [step4.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_2 :
    pairCheck (model4.B 2 ++ [step4.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_3 :
    pairCheck (model4.B 3 ++ [step4.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_7 :
    pairCheck (model4.B 7 ++ [step4.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair4_8 :
    pairCheck (model4.B 8 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair4_9 :
    pairCheck (model4.B 9 ++ [step4.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints4 (owner : Fin 10) :
    (model4.insert step4).B owner = model5.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair5_1 :
    pairCheck (model5.B 1 ++ [step5.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_2 :
    pairCheck (model5.B 2 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_3 :
    pairCheck (model5.B 3 ++ [step5.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_7 :
    pairCheck (model5.B 7 ++ [step5.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair5_8 :
    pairCheck (model5.B 8 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair5_9 :
    pairCheck (model5.B 9 ++ [step5.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints5 (owner : Fin 10) :
    (model5.insert step5).B owner = model6.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair6_1 :
    pairCheck (model6.B 1 ++ [step6.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_2 :
    pairCheck (model6.B 2 ++ [step6.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_3 :
    pairCheck (model6.B 3 ++ [step6.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_4 :
    pairCheck (model6.B 4 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_7 :
    pairCheck (model6.B 7 ++ [step6.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair6_8 :
    pairCheck (model6.B 8 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair6_9 :
    pairCheck (model6.B 9 ++ [step6.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints6 (owner : Fin 10) :
    (model6.insert step6).B owner = model7.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair7_3 :
    pairCheck (model7.B 3 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_4 :
    pairCheck (model7.B 4 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_5 :
    pairCheck (model7.B 5 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_6 :
    pairCheck (model7.B 6 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_8 :
    pairCheck (model7.B 8 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair7_9 :
    pairCheck (model7.B 9 ++ [step7.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints7 (owner : Fin 10) :
    (model7.insert step7).B owner = model8.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness0Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([6825000000000, -9000000000000], [1200000000000,
      9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([2400000000000,
      9000000000000], [6225000000000, -9000000000000]) (some (2, 3, 3)) (some (2, 3, 3)) (.next
      ([600000000000], [8025000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([0],
      [1800000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([-1200000000000,
      -9000000000000], [8025000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-6225000000000, 9000000000000], [8625000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-8025000000000], [8625000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3,
      1)) (some (0, 3, 1)) (some (0, 3, 1)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness0Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000], [375000000000]) (some (2, 0, 3))
      (some (2, 1, 3)) (.next ([6225000000000, -9000000000000], [2175000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1425000000000, 9000000000000],
      [6600000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-375000000000],
      [8400000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2175000000000, -9000000000000],
      [8400000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([-6600000000000, 9000000000000], [8025000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness0Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([8400000000000], [975000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) (.next ([6600000000000, -9000000000000], [2775000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([825000000000, 9000000000000],
      [7575000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-975000000000],
      [9375000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-2775000000000, -9000000000000],
      [9375000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-1800000000000, -9000000000000],
      [3600000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-7575000000000,
      9000000000000], [8400000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness1Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7575000000000, -9000000000000], [825000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([8175000000000, -9000000000000],
      [1200000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([7200000000000,
      -9000000000000], [1800000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([1800000000000, 9000000000000], [1800000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3,
      1)) (.next ([2775000000000, 9000000000000], [6600000000000, -9000000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([975000000000], [8400000000000]) (some (0, 3, 1)) (some (0, 3, 1))
      (.next ([0, 0], [1800000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-825000000000, -9000000000000], [8400000000000]) (some (0, 3, 1)) (some (0, 3, 2)) (.next
      ([-1200000000000, -9000000000000], [9375000000000, 0]) (some (0, 3, 2)) (some (3, 3, 2))
      (.next ([-1800000000000, -9000000000000], [9000000000000, 0]) (some (3, 3, 2)) (some (3, 3,
      2)) (.next ([-1800000000000, -9000000000000], [3600000000000, 18000000000000]) (some (3, 3,
      2)) (some (3, 3, 2)) (.next ([-6600000000000, 9000000000000], [9375000000000, 0]) (some (3, 3,
      2)) (some (3, 3, 2)) (.next ([-8400000000000], [9375000000000]) (some (3, 1, 2)) (some (3, 1,
      2)) (.terminal (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness1Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([6600000000000, -9000000000000], [1425000000000,
      9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([2175000000000,
      9000000000000], [6225000000000, -9000000000000]) (some (2, 3, 3)) (some (2, 3, 3)) (.next
      ([375000000000], [8025000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([0],
      [1800000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([-1425000000000,
      -9000000000000], [8025000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-6225000000000, 9000000000000], [8400000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-8025000000000], [8400000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3,
      1)) (some (0, 3, 1)) (some (0, 3, 1)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness1Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000], [600000000000]) (some (2, 0, 3))
      (some (2, 1, 3)) (.next ([6225000000000, -9000000000000], [2400000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1200000000000, 9000000000000],
      [6825000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-600000000000],
      [8625000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2400000000000, -9000000000000],
      [8625000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([-6825000000000, 9000000000000], [8025000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness2Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([7575000000000, -9000000000000], [825000000000,
      9000000000000]) (some (1, 0, 3)) (some (2, 0, 3)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([2775000000000,
      9000000000000], [6600000000000, -9000000000000]) (some (2, 3, 3)) (some (2, 3, 3)) (.next
      ([975000000000], [8400000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([0],
      [1800000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([-825000000000,
      -9000000000000], [8400000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-6600000000000, 9000000000000], [9375000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-8400000000000], [9375000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3,
      1)) (some (0, 3, 1)) (some (0, 3, 1)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness2Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([6600000000000, -9000000000000], [1425000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2175000000000,
      9000000000000], [6225000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next
      ([375000000000], [8025000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-1425000000000,
      -9000000000000], [8025000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1800000000000, -9000000000000], [3600000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-6225000000000, 9000000000000], [8400000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.next ([-8025000000000], [8400000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal
      (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness2Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000], [600000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) (.next ([6225000000000, -9000000000000], [2400000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([1200000000000, 9000000000000],
      [6825000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-600000000000],
      [8625000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-2400000000000, -9000000000000],
      [8625000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-1800000000000, -9000000000000],
      [3600000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-6825000000000,
      9000000000000], [8025000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness3Owner2 : ExclusionHint :=
    (.witnessedFan (.next ([7800000000000, -9000000000000], [825000000000,
      9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([6825000000000, -9000000000000],
      [1200000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([7200000000000,
      -9000000000000], [1800000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([1800000000000, 9000000000000], [1800000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3,
      1)) (.next ([2400000000000, 9000000000000], [6225000000000, -9000000000000]) (some (0, 3, 1))
      (some (0, 3, 1)) (.next ([600000000000], [8025000000000]) (some (0, 3, 1)) (some (0, 3, 1))
      (.next ([0, 0], [1800000000000, 9000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next
      ([-825000000000, -9000000000000], [8625000000000, 0]) (some (0, 3, 1)) (some (0, 3, 2)) (.next
      ([-1200000000000, -9000000000000], [8025000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next
      ([-1800000000000, -9000000000000], [9000000000000, 0]) (some (0, 3, 2)) (some (3, 3, 2))
      (.next ([-1800000000000, -9000000000000], [3600000000000, 18000000000000]) (some (3, 3, 2))
      (some (3, 3, 2)) (.next ([-6225000000000, 9000000000000], [8625000000000, 0]) (some (3, 3, 2))
      (some (3, 3, 2)) (.next ([-8025000000000], [8625000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.terminal (some (3, 1, 2)) (some (3, 1, 0)) (some (3, 1, 2)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness3Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000], [375000000000]) (some (1, 0, 3))
      (some (2, 0, 3)) (.next ([6225000000000, -9000000000000], [2175000000000, 9000000000000])
      (some (2, 0, 3)) (some (2, 0, 3)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 3, 3)) (.next ([1425000000000, 9000000000000],
      [6600000000000, -9000000000000]) (some (2, 3, 3)) (some (2, 3, 3)) (.next ([0],
      [1800000000000, 9000000000000]) (some (2, 3, 1)) (some (2, 3, 1)) (.next ([-375000000000],
      [8400000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-2175000000000, -9000000000000],
      [8400000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-1800000000000, -9000000000000],
      [3600000000000, 18000000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.next ([-6600000000000,
      9000000000000], [8025000000000]) (some (0, 3, 1)) (some (0, 3, 1)) (.terminal (some (0, 3, 1))
      (some (0, 3, 1)) (some (0, 3, 1)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness3Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([8400000000000], [975000000000]) (some (2, 0, 3))
      (some (2, 1, 3)) (.next ([6600000000000, -9000000000000], [2775000000000, 9000000000000])
      (some (2, 1, 3)) (some (2, 1, 3)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([825000000000, 9000000000000],
      [7575000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-975000000000],
      [9375000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2775000000000, -9000000000000],
      [9375000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([-7575000000000, 9000000000000], [8400000000000]) (some (0, 3, 3)) (some (0, 3, 3))
      (.terminal (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness4Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([6825000000000, -9000000000000], [1200000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2400000000000,
      9000000000000], [6225000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next
      ([600000000000], [8025000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-1200000000000,
      -9000000000000], [8025000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1800000000000, -9000000000000], [3600000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-6225000000000, 9000000000000], [8625000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.next ([-8025000000000], [8625000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal
      (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness4Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000], [375000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) (.next ([6225000000000, -9000000000000], [2175000000000, 9000000000000])
      (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([1425000000000, 9000000000000],
      [6600000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-375000000000],
      [8400000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-2175000000000, -9000000000000],
      [8400000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-1800000000000, -9000000000000],
      [3600000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-6600000000000,
      9000000000000], [8025000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness4Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([8400000000000], [975000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([6600000000000, -9000000000000], [2775000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([825000000000, 9000000000000],
      [7575000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-975000000000],
      [9375000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2775000000000, -9000000000000],
      [9375000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1800000000000, -9000000000000],
      [3600000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-7575000000000,
      9000000000000], [8400000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness5Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([7575000000000, -9000000000000], [825000000000,
      9000000000000]) (some (2, 0, 3)) (some (2, 1, 3)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([2775000000000,
      9000000000000], [6600000000000, -9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next
      ([975000000000], [8400000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (2, 1, 3)) (some (2, 1, 3)) (.next ([-825000000000,
      -9000000000000], [8400000000000, 0]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([-1800000000000, -9000000000000], [3600000000000, 18000000000000]) (some (0, 1, 3)) (some (0,
      3, 3)) (.next ([-6600000000000, 9000000000000], [9375000000000]) (some (0, 3, 3)) (some (0, 3,
      3)) (.next ([-8400000000000], [9375000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal
      (some (0, 3, 2)) (some (0, 3, 2)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness5Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6600000000000, -9000000000000], [1425000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2175000000000,
      9000000000000], [6225000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next
      ([375000000000], [8025000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1425000000000,
      -9000000000000], [8025000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-6225000000000, 9000000000000], [8400000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-8025000000000], [8400000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness5Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000], [600000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([6225000000000, -9000000000000], [2400000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1200000000000, 9000000000000],
      [6825000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-600000000000],
      [8625000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2400000000000, -9000000000000],
      [8625000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1800000000000, -9000000000000],
      [3600000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-6825000000000,
      9000000000000], [8025000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness6Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([6825000000000, -9000000000000], [1200000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([1800000000000, 9000000000000],
      [1800000000000, 9000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([2400000000000,
      9000000000000], [6225000000000, -9000000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.next
      ([600000000000], [8025000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-1200000000000,
      -9000000000000], [8025000000000]) (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-6225000000000, 9000000000000], [8625000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-8025000000000], [8625000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness6Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([8025000000000], [375000000000]) (some (3, 0, 1))
      (some (3, 0, 2)) (.next ([6225000000000, -9000000000000], [2175000000000, 9000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1800000000000, 9000000000000], [1800000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1425000000000, 9000000000000],
      [6600000000000, -9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([0, 0],
      [1800000000000, 9000000000000]) (some (3, 0, 2)) (some (3, 0, 2)) (.next ([-375000000000],
      [8400000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([-2175000000000, -9000000000000],
      [8400000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1800000000000, -9000000000000],
      [3600000000000, 18000000000000]) (some (3, 1, 2)) (some (3, 1, 3)) (.next ([-6600000000000,
      9000000000000], [8025000000000]) (some (3, 1, 3)) (some (3, 1, 3)) (.terminal (some (0, 1, 3))
      (some (0, 1, 3)) (some (0, 1, 3)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness7Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([1449000000000, 2370000000000], [99000000000,
      2370000000000]) (some (10, 1, 10)) (some (10, 2, 10)) (.next ([1350000000000], [225000000000])
      (some (10, 2, 10)) (some (10, 2, 10)) (.next ([5925000000000], [2700000000000]) (some (10, 2,
      10)) (some (10, 2, 10)) (.next ([5799000000000, 2370000000000], [2727000000000,
      -4740000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next ([6300000000000], [3075000000000])
      (some (8, 2, 10)) (some (8, 2, 10)) (.next ([6300000000000], [3300000000000]) (some (8, 2,
      10)) (some (8, 2, 10)) (.next ([600000000000], [375000000000]) (some (8, 2, 10)) (some (8, 2,
      10)) (.next ([4851000000000, -2370000000000], [3201000000000, -2370000000000]) (some (8, 2,
      10)) (some (8, 2, 10)) (.next ([5925000000000], [4050000000000]) (some (8, 2, 10)) (some (8,
      2, 10)) (.next ([5700000000000], [4275000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next
      ([1074000000000, 2370000000000], [849000000000, 2370000000000]) (some (8, 2, 10)) (some (8, 2,
      10)) (.next ([4950000000000], [4650000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next
      ([4377000000000, -4740000000000], [4149000000000, 2370000000000]) (some (8, 2, 10)) (some (8,
      2, 10)) (.next ([4725000000000], [4650000000000]) (some (8, 2, 10)) (some (8, 2, 10)) (.next
      ([375000000000], [375000000000]) (some (8, 2, 10)) (some (8, 2, 10))
      fan7Owner0Part0))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness7Owner1 : ExclusionHint :=
    (.witnessedFan (.next ([3675000000000], [825000000000]) none none (.next
      ([1800000000000, 9000000000000], [1800000000000, 9000000000000]) none none (.next
      ([1800000000000, 9000000000000], [2700000000000, -9000000000000]) none none (.next
      ([1800000000000, 9000000000000], [3675000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([0, 0], [1875000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([-825000000000], [4500000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([-1800000000000,
      -9000000000000], [3600000000000, 18000000000000]) (some (3, 1, 2)) none (.next
      ([-2700000000000, 9000000000000], [4500000000000, 0]) none none (.next ([-3675000000000],
      [5475000000000, 9000000000000]) none none (.terminal none none none)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness7Owner7 : ExclusionHint :=
    (.witnessedFan (.next ([3675000000000], [3525000000000, -9000000000000])
      (some (2, 0, 1)) (some (3, 0, 2)) (.next ([3675000000000], [5325000000000]) (some (3, 0, 2))
      (some (3, 0, 2)) (.next ([1800000000000, 9000000000000], [5400000000000, -18000000000000])
      (some (3, 0, 2)) (some (3, 0, 2)) (.next ([1800000000000, 9000000000000], [7200000000000,
      -9000000000000]) (some (3, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [7200000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3525000000000, 9000000000000],
      [7200000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5325000000000],
      [9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-5400000000000, 18000000000000],
      [7200000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-7200000000000,
      9000000000000], [9000000000000, 0]) (some (4, 0, 2)) (some (4, 1, 2)) (.terminal (some (4, 1,
      2)) (some (0, 1, 2)) (some (4, 1, 2)))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown200000210000
