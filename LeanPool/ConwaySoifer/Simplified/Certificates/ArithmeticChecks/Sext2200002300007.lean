/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext220000230000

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

namespace ConwaySoifer.Simplified.Certificates.Sext220000230000

open ConwaySoifer.Certificates

theorem checkedPair56_0 :
    pairCheck (model56.B 0 ++ [step56.q]) 9000000000000 0 15 0 1 100 12 = true := by
  rfl

theorem checkedPair56_1 :
    pairCheck (model56.B 1 ++ [step56.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair56_2 :
    pairCheck (model56.B 2 ++ [step56.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair56_3 :
    pairCheck (model56.B 3 ++ [step56.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair56_4 :
    pairCheck (model56.B 4 ++ [step56.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair56_5 :
    pairCheck (model56.B 5 ++ [step56.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair56_6 :
    pairCheck (model56.B 6 ++ [step56.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair56_8 :
    pairCheck (model56.B 8 ++ [step56.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair56_9 :
    pairCheck (model56.B 9 ++ [step56.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints56 (owner : Fin 10) :
    (model56.insert step56).B owner = model57.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair57_0 :
    pairCheck (model57.B 0 ++ [step57.q]) 9000000000000 0 15 0 1 100 12 = true := by
  rfl

theorem checkedPair57_1 :
    pairCheck (model57.B 1 ++ [step57.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair57_2 :
    pairCheck (model57.B 2 ++ [step57.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair57_3 :
    pairCheck (model57.B 3 ++ [step57.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair57_5 :
    pairCheck (model57.B 5 ++ [step57.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair57_6 :
    pairCheck (model57.B 6 ++ [step57.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair57_7 :
    pairCheck (model57.B 7 ++ [step57.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair57_9 :
    pairCheck (model57.B 9 ++ [step57.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints57 (owner : Fin 10) :
    (model57.insert step57).B owner = model58.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair58_0 :
    pairCheck (model58.B 0 ++ [step58.q]) 9000000000000 2 15 0 1 100 12 = true := by
  rfl

theorem checkedPair58_1 :
    pairCheck (model58.B 1 ++ [step58.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair58_2 :
    pairCheck (model58.B 2 ++ [step58.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair58_4 :
    pairCheck (model58.B 4 ++ [step58.q]) 9000000000000 1 6 0 1 100 12 = true := by
  rfl

theorem checkedPair58_5 :
    pairCheck (model58.B 5 ++ [step58.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair58_6 :
    pairCheck (model58.B 6 ++ [step58.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair58_7 :
    pairCheck (model58.B 7 ++ [step58.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair58_9 :
    pairCheck (model58.B 9 ++ [step58.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints58 (owner : Fin 10) :
    (model58.insert step58).B owner = model59.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair59_0 :
    pairCheck (model59.B 0 ++ [step59.q]) 9000000000000 2 15 0 1 100 12 = true := by
  rfl

theorem checkedPair59_1 :
    pairCheck (model59.B 1 ++ [step59.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair59_2 :
    pairCheck (model59.B 2 ++ [step59.q]) 9000000000000 2 5 0 1 100 12 = true := by
  rfl

theorem checkedPair59_5 :
    pairCheck (model59.B 5 ++ [step59.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair59_6 :
    pairCheck (model59.B 6 ++ [step59.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair59_7 :
    pairCheck (model59.B 7 ++ [step59.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair59_9 :
    pairCheck (model59.B 9 ++ [step59.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints59 (owner : Fin 10) :
    (model59.insert step59).B owner = model60.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair60_0 :
    pairCheck (model60.B 0 ++ [step60.q]) 9000000000000 2 15 0 1 100 12 = true := by
  rfl

theorem checkedPair60_1 :
    pairCheck (model60.B 1 ++ [step60.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair60_4 :
    pairCheck (model60.B 4 ++ [step60.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair60_5 :
    pairCheck (model60.B 5 ++ [step60.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair60_6 :
    pairCheck (model60.B 6 ++ [step60.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair60_7 :
    pairCheck (model60.B 7 ++ [step60.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair60_8 :
    pairCheck (model60.B 8 ++ [step60.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair60_9 :
    pairCheck (model60.B 9 ++ [step60.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints60 (owner : Fin 10) :
    (model60.insert step60).B owner = model61.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair61_0 :
    pairCheck (model61.B 0 ++ [step61.q]) 9000000000000 2 15 0 1 100 12 = true := by
  rfl

theorem checkedPair61_1 :
    pairCheck (model61.B 1 ++ [step61.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair61_4 :
    pairCheck (model61.B 4 ++ [step61.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair61_5 :
    pairCheck (model61.B 5 ++ [step61.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair61_6 :
    pairCheck (model61.B 6 ++ [step61.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair61_7 :
    pairCheck (model61.B 7 ++ [step61.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair61_8 :
    pairCheck (model61.B 8 ++ [step61.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair61_9 :
    pairCheck (model61.B 9 ++ [step61.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints61 (owner : Fin 10) :
    (model61.insert step61).B owner = model62.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair62_0 :
    pairCheck (model62.B 0 ++ [step62.q]) 9000000000000 6 15 0 1 100 12 = true := by
  rfl

theorem checkedPair62_1 :
    pairCheck (model62.B 1 ++ [step62.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair62_2 :
    pairCheck (model62.B 2 ++ [step62.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair62_5 :
    pairCheck (model62.B 5 ++ [step62.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair62_6 :
    pairCheck (model62.B 6 ++ [step62.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair62_7 :
    pairCheck (model62.B 7 ++ [step62.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair62_8 :
    pairCheck (model62.B 8 ++ [step62.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair62_9 :
    pairCheck (model62.B 9 ++ [step62.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints62 (owner : Fin 10) :
    (model62.insert step62).B owner = model63.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair63_1 :
    pairCheck (model63.B 1 ++ [step63.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair63_5 :
    pairCheck (model63.B 5 ++ [step63.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair63_6 :
    pairCheck (model63.B 6 ++ [step63.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair63_7 :
    pairCheck (model63.B 7 ++ [step63.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair63_8 :
    pairCheck (model63.B 8 ++ [step63.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair63_9 :
    pairCheck (model63.B 9 ++ [step63.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints63 (owner : Fin 10) :
    (model63.insert step63).B owner = model64.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Sext220000230000
