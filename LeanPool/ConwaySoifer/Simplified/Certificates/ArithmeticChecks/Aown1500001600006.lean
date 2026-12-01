/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown150000160000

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

namespace ConwaySoifer.Simplified.Certificates.Aown150000160000

open ConwaySoifer.Certificates

theorem checkedPair48_0 :
    pairCheck (model48.B 0 ++ [step48.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair48_1 :
    pairCheck (model48.B 1 ++ [step48.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair48_2 :
    pairCheck (model48.B 2 ++ [step48.q]) 9000000000000 0 7 0 1 100 12 = true := by
  rfl

theorem checkedPair48_3 :
    pairCheck (model48.B 3 ++ [step48.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair48_6 :
    pairCheck (model48.B 6 ++ [step48.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair48_7 :
    pairCheck (model48.B 7 ++ [step48.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair48_8 :
    pairCheck (model48.B 8 ++ [step48.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair48_9 :
    pairCheck (model48.B 9 ++ [step48.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints48 (owner : Fin 10) :
    (model48.insert step48).B owner = model49.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair49_0 :
    pairCheck (model49.B 0 ++ [step49.q]) 9000000000000 6 11 0 1 100 12 = true := by
  rfl

theorem checkedPair49_1 :
    pairCheck (model49.B 1 ++ [step49.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair49_2 :
    pairCheck (model49.B 2 ++ [step49.q]) 9000000000000 1 7 0 1 100 12 = true := by
  rfl

theorem checkedPair49_5 :
    pairCheck (model49.B 5 ++ [step49.q]) 9000000000000 1 5 0 1 100 12 = true := by
  rfl

theorem checkedPair49_6 :
    pairCheck (model49.B 6 ++ [step49.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair49_7 :
    pairCheck (model49.B 7 ++ [step49.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair49_8 :
    pairCheck (model49.B 8 ++ [step49.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair49_9 :
    pairCheck (model49.B 9 ++ [step49.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints49 (owner : Fin 10) :
    (model49.insert step49).B owner = model50.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair50_1 :
    pairCheck (model50.B 1 ++ [step50.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair50_4 :
    pairCheck (model50.B 4 ++ [step50.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair50_5 :
    pairCheck (model50.B 5 ++ [step50.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair50_6 :
    pairCheck (model50.B 6 ++ [step50.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair50_7 :
    pairCheck (model50.B 7 ++ [step50.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair50_8 :
    pairCheck (model50.B 8 ++ [step50.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair50_9 :
    pairCheck (model50.B 9 ++ [step50.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints50 (owner : Fin 10) :
    (model50.insert step50).B owner = model51.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair51_1 :
    pairCheck (model51.B 1 ++ [step51.q]) 9000000000000 2 3 0 1 100 12 = true := by
  rfl

theorem checkedPair51_2 :
    pairCheck (model51.B 2 ++ [step51.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair51_3 :
    pairCheck (model51.B 3 ++ [step51.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair51_4 :
    pairCheck (model51.B 4 ++ [step51.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair51_7 :
    pairCheck (model51.B 7 ++ [step51.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair51_8 :
    pairCheck (model51.B 8 ++ [step51.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair51_9 :
    pairCheck (model51.B 9 ++ [step51.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints51 (owner : Fin 10) :
    (model51.insert step51).B owner = model52.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair52_3 :
    pairCheck (model52.B 3 ++ [step52.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair52_4 :
    pairCheck (model52.B 4 ++ [step52.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair52_5 :
    pairCheck (model52.B 5 ++ [step52.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair52_6 :
    pairCheck (model52.B 6 ++ [step52.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair52_7 :
    pairCheck (model52.B 7 ++ [step52.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair52_8 :
    pairCheck (model52.B 8 ++ [step52.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair52_9 :
    pairCheck (model52.B 9 ++ [step52.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints52 (owner : Fin 10) :
    (model52.insert step52).B owner = model53.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair53_3 :
    pairCheck (model53.B 3 ++ [step53.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair53_4 :
    pairCheck (model53.B 4 ++ [step53.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair53_5 :
    pairCheck (model53.B 5 ++ [step53.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair53_7 :
    pairCheck (model53.B 7 ++ [step53.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair53_8 :
    pairCheck (model53.B 8 ++ [step53.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair53_9 :
    pairCheck (model53.B 9 ++ [step53.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints53 (owner : Fin 10) :
    (model53.insert step53).B owner = model54.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Aown150000160000
