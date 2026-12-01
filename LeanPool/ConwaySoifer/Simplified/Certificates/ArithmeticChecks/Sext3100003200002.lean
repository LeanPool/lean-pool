/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext310000320000

meta import Mathlib.Tactic.FinCases  -- shake: keep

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

namespace ConwaySoifer.Simplified.Certificates.Sext310000320000

open ConwaySoifer.Certificates

theorem checkedPair16_0 :
    pairCheck (model16.B 0 ++ [step16.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair16_1 :
    pairCheck (model16.B 1 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_2 :
    pairCheck (model16.B 2 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_4 :
    pairCheck (model16.B 4 ++ [step16.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_5 :
    pairCheck (model16.B 5 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair16_6 :
    pairCheck (model16.B 6 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_7 :
    pairCheck (model16.B 7 ++ [step16.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair16_9 :
    pairCheck (model16.B 9 ++ [step16.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints16 (owner : Fin 10) :
    (model16.insert step16).B owner = model17.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair17_0 :
    pairCheck (model17.B 0 ++ [step17.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair17_1 :
    pairCheck (model17.B 1 ++ [step17.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_2 :
    pairCheck (model17.B 2 ++ [step17.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair17_5 :
    pairCheck (model17.B 5 ++ [step17.q]) 9000000000000 1 4 0 1 100 12 = true := by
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
    pairCheck (model17.B 9 ++ [step17.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints17 (owner : Fin 10) :
    (model17.insert step17).B owner = model18.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair18_0 :
    pairCheck (model18.B 0 ++ [step18.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair18_1 :
    pairCheck (model18.B 1 ++ [step18.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_2 :
    pairCheck (model18.B 2 ++ [step18.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair18_5 :
    pairCheck (model18.B 5 ++ [step18.q]) 9000000000000 1 4 0 1 100 12 = true := by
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
    pairCheck (model18.B 9 ++ [step18.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints18 (owner : Fin 10) :
    (model18.insert step18).B owner = model19.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair19_0 :
    pairCheck (model19.B 0 ++ [step19.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair19_1 :
    pairCheck (model19.B 1 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_2 :
    pairCheck (model19.B 2 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_3 :
    pairCheck (model19.B 3 ++ [step19.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair19_6 :
    pairCheck (model19.B 6 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_7 :
    pairCheck (model19.B 7 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_8 :
    pairCheck (model19.B 8 ++ [step19.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair19_9 :
    pairCheck (model19.B 9 ++ [step19.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints19 (owner : Fin 10) :
    (model19.insert step19).B owner = model20.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair20_1 :
    pairCheck (model20.B 1 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_2 :
    pairCheck (model20.B 2 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_5 :
    pairCheck (model20.B 5 ++ [step20.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair20_6 :
    pairCheck (model20.B 6 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_7 :
    pairCheck (model20.B 7 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_8 :
    pairCheck (model20.B 8 ++ [step20.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair20_9 :
    pairCheck (model20.B 9 ++ [step20.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints20 (owner : Fin 10) :
    (model20.insert step20).B owner = model21.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair21_0 :
    pairCheck (model21.B 0 ++ [step21.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair21_1 :
    pairCheck (model21.B 1 ++ [step21.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_4 :
    pairCheck (model21.B 4 ++ [step21.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair21_5 :
    pairCheck (model21.B 5 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair21_6 :
    pairCheck (model21.B 6 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_7 :
    pairCheck (model21.B 7 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_8 :
    pairCheck (model21.B 8 ++ [step21.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair21_9 :
    pairCheck (model21.B 9 ++ [step21.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints21 (owner : Fin 10) :
    (model21.insert step21).B owner = model22.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair22_0 :
    pairCheck (model22.B 0 ++ [step22.q]) 9000000000000 5 11 0 1 100 12 = true := by
  rfl

theorem checkedPair22_1 :
    pairCheck (model22.B 1 ++ [step22.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_4 :
    pairCheck (model22.B 4 ++ [step22.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair22_5 :
    pairCheck (model22.B 5 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair22_6 :
    pairCheck (model22.B 6 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_7 :
    pairCheck (model22.B 7 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_8 :
    pairCheck (model22.B 8 ++ [step22.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair22_9 :
    pairCheck (model22.B 9 ++ [step22.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints22 (owner : Fin 10) :
    (model22.insert step22).B owner = model23.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair23_1 :
    pairCheck (model23.B 1 ++ [step23.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_4 :
    pairCheck (model23.B 4 ++ [step23.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair23_5 :
    pairCheck (model23.B 5 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair23_6 :
    pairCheck (model23.B 6 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_7 :
    pairCheck (model23.B 7 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_8 :
    pairCheck (model23.B 8 ++ [step23.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair23_9 :
    pairCheck (model23.B 9 ++ [step23.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints23 (owner : Fin 10) :
    (model23.insert step23).B owner = model24.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Sext310000320000
