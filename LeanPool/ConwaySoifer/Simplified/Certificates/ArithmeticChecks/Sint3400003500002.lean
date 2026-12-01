/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sint340000350000

meta import Mathlib.Tactic.FinCases  -- shake: keep

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint3400003500002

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

namespace ConwaySoifer.Simplified.Certificates.Sint340000350000

open ConwaySoifer.Certificates

theorem checkedPair16_0 :
    pairCheck (model16.B 0 ++ [step16.q]) 9000000000000 5 9 0 1 100 12 = true := by
  rfl

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_2 :
    pairCheck (model16.B 2 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_5 :
    pairCheck (model16.B 5 ++ [step16.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair16_6 :
    pairCheck (model16.B 6 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_7 :
    pairCheck (model16.B 7 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_9 :
    pairCheck (model16.B 9 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints16 (owner : Fin 10) :
    (model16.insert step16).B owner = model17.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair17_0 :
    pairCheck (model17.B 0 ++ [step17.q]) 9000000000000 5 9 0 1 100 12 = true := by
  rfl

theorem checkedPair17_1 :
    pairCheck (model17.B 1 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_2 :
    pairCheck (model17.B 2 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_3 :
    pairCheck (model17.B 3 ++ [step17.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair17_6 :
    pairCheck (model17.B 6 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_7 :
    pairCheck (model17.B 7 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_8 :
    pairCheck (model17.B 8 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_9 :
    pairCheck (model17.B 9 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints17 (owner : Fin 10) :
    (model17.insert step17).B owner = model18.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair18_1 :
    pairCheck (model18.B 1 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_2 :
    pairCheck (model18.B 2 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_3 :
    pairCheck (model18.B 3 ++ [step18.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair18_6 :
    pairCheck (model18.B 6 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_7 :
    pairCheck (model18.B 7 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_8 :
    pairCheck (model18.B 8 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_9 :
    pairCheck (model18.B 9 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints18 (owner : Fin 10) :
    (model18.insert step18).B owner = model19.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair19_0 :
    pairCheck (model19.B 0 ++ [step19.q]) 9000000000000 5 9 0 1 100 12 = true := by
  rfl

theorem checkedPair19_1 :
    pairCheck (model19.B 1 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_2 :
    pairCheck (model19.B 2 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_3 :
    pairCheck (model19.B 3 ++ [step19.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair19_6 :
    pairCheck (model19.B 6 ++ [step19.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_7 :
    pairCheck (model19.B 7 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_8 :
    pairCheck (model19.B 8 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_9 :
    pairCheck (model19.B 9 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints19 (owner : Fin 10) :
    (model19.insert step19).B owner = model20.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair20_0 :
    pairCheck (model20.B 0 ++ [step20.q]) 9000000000000 5 9 0 1 100 12 = true := by
  rfl

theorem checkedPair20_1 :
    pairCheck (model20.B 1 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_2 :
    pairCheck (model20.B 2 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_3 :
    pairCheck (model20.B 3 ++ [step20.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair20_6 :
    pairCheck (model20.B 6 ++ [step20.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_7 :
    pairCheck (model20.B 7 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_8 :
    pairCheck (model20.B 8 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_9 :
    pairCheck (model20.B 9 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints20 (owner : Fin 10) :
    (model20.insert step20).B owner = model21.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair21_0 :
    pairCheck (model21.B 0 ++ [step21.q]) 9000000000000 5 9 0 1 100 12 = true := by
  rfl

theorem checkedPair21_1 :
    pairCheck (model21.B 1 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_2 :
    pairCheck (model21.B 2 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_3 :
    pairCheck (model21.B 3 ++ [step21.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair21_6 :
    pairCheck (model21.B 6 ++ [step21.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_7 :
    pairCheck (model21.B 7 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_8 :
    pairCheck (model21.B 8 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_9 :
    pairCheck (model21.B 9 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints21 (owner : Fin 10) :
    (model21.insert step21).B owner = model22.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair22_1 :
    pairCheck (model22.B 1 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_2 :
    pairCheck (model22.B 2 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_3 :
    pairCheck (model22.B 3 ++ [step22.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair22_6 :
    pairCheck (model22.B 6 ++ [step22.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_7 :
    pairCheck (model22.B 7 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_8 :
    pairCheck (model22.B 8 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_9 :
    pairCheck (model22.B 9 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints22 (owner : Fin 10) :
    (model22.insert step22).B owner = model23.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair23_1 :
    pairCheck (model23.B 1 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_2 :
    pairCheck (model23.B 2 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_3 :
    pairCheck (model23.B 3 ++ [step23.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair23_4 :
    pairCheck (model23.B 4 ++ [step23.q]) 9000000000000 0 9 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_8 :
    pairCheck (model23.B 8 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_9 :
    pairCheck (model23.B 9 ++ [step23.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints23 (owner : Fin 10) :
    (model23.insert step23).B owner = model24.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner3 : ExclusionHint :=
    (.witnessedFan (.next ([5745000000000], [375000000000]) (some (3, 5, 3))
      (some (4, 5, 3)) (.next ([2685000000000, -9000000000000], [375000000000]) (some (4, 5, 3))
      (some (4, 5, 3)) (.next ([4410000000000], [2310000000000, 9000000000000]) (some (4, 5, 3))
      (some (4, 5, 3)) fan16Owner3Part0))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness16Owner8 : ExclusionHint :=
    (.witnessedFan (.next ([6120000000000], [3255000000000]) (some (0, 0,
      3)) (some (0, 1, 3)) (.next ([2340000000000], [3255000000000]) (some (0, 1, 3)) (some (0, 1,
      3)) (.next ([1155000000000], [4965000000000]) (some (0, 1, 3)) (some (0, 3, 3)) (.next
      ([630000000000], [3780000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([0],
      [3780000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-3255000000000], [9375000000000])
      (some (0, 3, 2)) (some (0, 3, 2)) (.next ([-3255000000000], [5595000000000]) (some (0, 3, 2))
      (some (0, 3, 2)) (.next ([-4965000000000], [6120000000000]) (some (0, 3, 2)) (some (0, 3, 2))
      (.next ([-3780000000000], [4410000000000]) (some (0, 3, 2)) (some (0, 3, 2)) (.terminal (some
      (0, 3, 2)) (some (0, 3, 0)) (some (0, 3, 2)))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness17Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([5508000000000], [657000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) (.next ([5508000000000, 0], [3060000000000, 9000000000000]) (some (3, 1, 2))
      (some (4, 1, 2)) (.next ([3060000000000, 9000000000000], [3105000000000, -9000000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([0, 0], [3060000000000, 9000000000000]) (some (4, 1,
      2)) (some (4, 1, 3)) (.next ([-657000000000], [6165000000000]) (some (4, 1, 3)) (some (4, 2,
      3)) (.next ([-3060000000000, -9000000000000], [8568000000000, 9000000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-3105000000000, 9000000000000], [6165000000000, 0]) (some (4, 2, 3))
      (some (4, 2, 3)) (.terminal (some (4, 2, 3)) (some (0, 2, 3)) (some (4, 2, 3)))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6288000000000], [117000000000]) (some (7, 9, 3))
      (some (7, 9, 4)) fan18Owner0Part2))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness18Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([4335000000000, 0], [1605000000000,
      -9000000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([2835000000000], [1830000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([3060000000000, 9000000000000], [3105000000000,
      -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([4335000000000], [4665000000000])
      (some (4, 1, 2)) (some (4, 1, 3)) (.next ([1275000000000, -9000000000000], [7725000000000,
      9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0, 0], [3060000000000,
      9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-1605000000000, 9000000000000],
      [5940000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-1830000000000],
      [4665000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-3105000000000, 9000000000000],
      [6165000000000, 0]) (some (0, 2, 3)) (some (0, 2, 4)) (.next ([-4665000000000],
      [9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-7725000000000, -9000000000000],
      [9000000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.terminal (some (0, 2, 4)) (some (0, 2,
      4)) (some (0, 2, 4)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness21Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([3750000000000], [2880000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([3060000000000, 9000000000000], [3105000000000, -9000000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([465000000000], [2415000000000]) (some (4, 1, 2))
      (some (4, 1, 3)) (.next ([690000000000, -9000000000000], [5940000000000, 9000000000000]) (some
      (4, 1, 3)) (some (4, 1, 3)) (.next ([180000000000, 9000000000000], [3570000000000,
      -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0, 0], [3060000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2880000000000], [6630000000000])
      (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3105000000000, 9000000000000], [6165000000000, 0])
      (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-2415000000000], [2880000000000]) (some (0, 2, 3))
      (some (0, 2, 3)) (.next ([-5940000000000, -9000000000000], [6630000000000]) (some (0, 2, 3))
      (some (0, 2, 4)) (.next ([-3570000000000, 9000000000000], [3750000000000, 0]) (some (0, 2, 4))
      (some (0, 2, 4)) (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6288000000000], [117000000000]) (some (7, 9, 3))
      (some (7, 9, 4)) fan22Owner0Part2))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness22Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([4500000000000], [2880000000000]) (some (4, 0,
      2)) (some (4, 1, 2)) (.next ([3060000000000, 9000000000000], [3105000000000, -9000000000000])
      (some (4, 1, 2)) (some (4, 1, 2)) (.next ([1215000000000], [1665000000000]) (some (4, 1, 2))
      (some (4, 1, 3)) (.next ([1440000000000, -9000000000000], [5940000000000, 9000000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.next ([180000000000, 9000000000000], [4320000000000,
      -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0, 0], [3060000000000,
      9000000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2880000000000], [7380000000000])
      (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-3105000000000, 9000000000000], [6165000000000, 0])
      (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-1665000000000], [2880000000000]) (some (0, 2, 3))
      (some (0, 2, 3)) (.next ([-5940000000000, -9000000000000], [7380000000000]) (some (0, 2, 3))
      (some (0, 2, 4)) (.next ([-4320000000000, 9000000000000], [4500000000000, 0]) (some (0, 2, 4))
      (some (0, 2, 4)) (.terminal (some (0, 2, 4)) (some (0, 2, 4)) (some (0, 2, 4)))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner0 : ExclusionHint :=
    (.witnessedFan (.next ([6288000000000], [117000000000]) (some (7, 9, 9))
      (some (7, 9, 9)) fan23Owner0Part2))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness23Owner5 : ExclusionHint :=
    (.witnessedFan (.next ([3900000000000, -9000000000000], [225000000000,
      9000000000000]) (some (3, 0, 2)) (some (3, 1, 2)) (.next ([5895000000000, 9000000000000],
      [1065000000000, -9000000000000]) (some (3, 1, 2)) (some (3, 1, 4)) (.next ([2040000000000],
      [795000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([3060000000000, 9000000000000],
      [3105000000000, -9000000000000]) (some (3, 1, 4)) (some (3, 1, 4)) (.next ([2835000000000],
      [4125000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([0, 0], [3060000000000,
      9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-225000000000, -9000000000000],
      [4125000000000]) (some (0, 1, 4)) (some (0, 2, 4)) (.next ([-1065000000000, 9000000000000],
      [6960000000000, 0]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-795000000000],
      [2835000000000]) (some (0, 2, 4)) (some (0, 2, 4)) (.next ([-3105000000000, 9000000000000],
      [6165000000000, 0]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-4125000000000],
      [6960000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2, 3)) (some (0, 2,
      3)) (some (0, 2, 3)))))))))))))))

end ConwaySoifer.Simplified.Certificates.Sint340000350000
