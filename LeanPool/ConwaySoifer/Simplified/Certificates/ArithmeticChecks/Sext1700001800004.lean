/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext170000180000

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

namespace ConwaySoifer.Simplified.Certificates.Sext170000180000

open ConwaySoifer.Certificates

theorem checkedPair32_0 :
    pairCheck (model32.B 0 ++ [step32.q]) 9000000000000 0 9 0 1 100 12 = true := by
  rfl

theorem checkedPair32_1 :
    pairCheck (model32.B 1 ++ [step32.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_2 :
    pairCheck (model32.B 2 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_3 :
    pairCheck (model32.B 3 ++ [step32.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair32_4 :
    pairCheck (model32.B 4 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair32_5 :
    pairCheck (model32.B 5 ++ [step32.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair32_6 :
    pairCheck (model32.B 6 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_8 :
    pairCheck (model32.B 8 ++ [step32.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair32_9 :
    pairCheck (model32.B 9 ++ [step32.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints32 (owner : Fin 10) :
    (model32.insert step32).B owner = model33.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair33_2 :
    pairCheck (model33.B 2 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair33_3 :
    pairCheck (model33.B 3 ++ [step33.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair33_4 :
    pairCheck (model33.B 4 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair33_5 :
    pairCheck (model33.B 5 ++ [step33.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair33_7 :
    pairCheck (model33.B 7 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_8 :
    pairCheck (model33.B 8 ++ [step33.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair33_9 :
    pairCheck (model33.B 9 ++ [step33.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints33 (owner : Fin 10) :
    (model33.insert step33).B owner = model34.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair34_0 :
    pairCheck (model34.B 0 ++ [step34.q]) 9000000000000 0 9 0 1 100 12 = true := by
  rfl

theorem checkedPair34_1 :
    pairCheck (model34.B 1 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair34_2 :
    pairCheck (model34.B 2 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair34_3 :
    pairCheck (model34.B 3 ++ [step34.q]) 9000000000000 4 6 0 1 100 12 = true := by
  rfl

theorem checkedPair34_5 :
    pairCheck (model34.B 5 ++ [step34.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair34_6 :
    pairCheck (model34.B 6 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_7 :
    pairCheck (model34.B 7 ++ [step34.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair34_9 :
    pairCheck (model34.B 9 ++ [step34.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints34 (owner : Fin 10) :
    (model34.insert step34).B owner = model35.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair35_0 :
    pairCheck (model35.B 0 ++ [step35.q]) 9000000000000 0 9 0 1 100 12 = true := by
  rfl

theorem checkedPair35_1 :
    pairCheck (model35.B 1 ++ [step35.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair35_2 :
    pairCheck (model35.B 2 ++ [step35.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair35_4 :
    pairCheck (model35.B 4 ++ [step35.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair35_5 :
    pairCheck (model35.B 5 ++ [step35.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair35_6 :
    pairCheck (model35.B 6 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_7 :
    pairCheck (model35.B 7 ++ [step35.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair35_9 :
    pairCheck (model35.B 9 ++ [step35.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints35 (owner : Fin 10) :
    (model35.insert step35).B owner = model36.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair36_0 :
    pairCheck (model36.B 0 ++ [step36.q]) 9000000000000 2 9 0 1 100 12 = true := by
  rfl

theorem checkedPair36_1 :
    pairCheck (model36.B 1 ++ [step36.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair36_2 :
    pairCheck (model36.B 2 ++ [step36.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair36_5 :
    pairCheck (model36.B 5 ++ [step36.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair36_6 :
    pairCheck (model36.B 6 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_7 :
    pairCheck (model36.B 7 ++ [step36.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair36_9 :
    pairCheck (model36.B 9 ++ [step36.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints36 (owner : Fin 10) :
    (model36.insert step36).B owner = model37.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair37_0 :
    pairCheck (model37.B 0 ++ [step37.q]) 9000000000000 2 9 0 1 100 12 = true := by
  rfl

theorem checkedPair37_1 :
    pairCheck (model37.B 1 ++ [step37.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair37_4 :
    pairCheck (model37.B 4 ++ [step37.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair37_5 :
    pairCheck (model37.B 5 ++ [step37.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair37_6 :
    pairCheck (model37.B 6 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_7 :
    pairCheck (model37.B 7 ++ [step37.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair37_8 :
    pairCheck (model37.B 8 ++ [step37.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair37_9 :
    pairCheck (model37.B 9 ++ [step37.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints37 (owner : Fin 10) :
    (model37.insert step37).B owner = model38.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair38_0 :
    pairCheck (model38.B 0 ++ [step38.q]) 9000000000000 3 9 0 1 100 12 = true := by
  rfl

theorem checkedPair38_3 :
    pairCheck (model38.B 3 ++ [step38.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair38_4 :
    pairCheck (model38.B 4 ++ [step38.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair38_5 :
    pairCheck (model38.B 5 ++ [step38.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair38_6 :
    pairCheck (model38.B 6 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_7 :
    pairCheck (model38.B 7 ++ [step38.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair38_8 :
    pairCheck (model38.B 8 ++ [step38.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair38_9 :
    pairCheck (model38.B 9 ++ [step38.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints38 (owner : Fin 10) :
    (model38.insert step38).B owner = model39.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair39_0 :
    pairCheck (model39.B 0 ++ [step39.q]) 9000000000000 0 9 0 1 100 12 = true := by
  rfl

theorem checkedPair39_2 :
    pairCheck (model39.B 2 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair39_3 :
    pairCheck (model39.B 3 ++ [step39.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_4 :
    pairCheck (model39.B 4 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair39_5 :
    pairCheck (model39.B 5 ++ [step39.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair39_6 :
    pairCheck (model39.B 6 ++ [step39.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair39_8 :
    pairCheck (model39.B 8 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair39_9 :
    pairCheck (model39.B 9 ++ [step39.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints39 (owner : Fin 10) :
    (model39.insert step39).B owner = model40.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Sext170000180000
