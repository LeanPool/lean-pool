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

theorem checkedPair24_0 :
    pairCheck (model24.B 0 ++ [step24.q]) 9000000000000 0 11 0 1 100 12 = true := by
  rfl

theorem checkedPair24_1 :
    pairCheck (model24.B 1 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_2 :
    pairCheck (model24.B 2 ++ [step24.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair24_3 :
    pairCheck (model24.B 3 ++ [step24.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_5 :
    pairCheck (model24.B 5 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair24_6 :
    pairCheck (model24.B 6 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_7 :
    pairCheck (model24.B 7 ++ [step24.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair24_9 :
    pairCheck (model24.B 9 ++ [step24.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints24 (owner : Fin 10) :
    (model24.insert step24).B owner = model25.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair25_0 :
    pairCheck (model25.B 0 ++ [step25.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair25_1 :
    pairCheck (model25.B 1 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_2 :
    pairCheck (model25.B 2 ++ [step25.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair25_5 :
    pairCheck (model25.B 5 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair25_6 :
    pairCheck (model25.B 6 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_7 :
    pairCheck (model25.B 7 ++ [step25.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair25_9 :
    pairCheck (model25.B 9 ++ [step25.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints25 (owner : Fin 10) :
    (model25.insert step25).B owner = model26.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair26_0 :
    pairCheck (model26.B 0 ++ [step26.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair26_1 :
    pairCheck (model26.B 1 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_4 :
    pairCheck (model26.B 4 ++ [step26.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair26_5 :
    pairCheck (model26.B 5 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair26_6 :
    pairCheck (model26.B 6 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_7 :
    pairCheck (model26.B 7 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_8 :
    pairCheck (model26.B 8 ++ [step26.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair26_9 :
    pairCheck (model26.B 9 ++ [step26.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints26 (owner : Fin 10) :
    (model26.insert step26).B owner = model27.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair27_0 :
    pairCheck (model27.B 0 ++ [step27.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair27_1 :
    pairCheck (model27.B 1 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_4 :
    pairCheck (model27.B 4 ++ [step27.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair27_5 :
    pairCheck (model27.B 5 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair27_6 :
    pairCheck (model27.B 6 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_7 :
    pairCheck (model27.B 7 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_8 :
    pairCheck (model27.B 8 ++ [step27.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair27_9 :
    pairCheck (model27.B 9 ++ [step27.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints27 (owner : Fin 10) :
    (model27.insert step27).B owner = model28.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair28_0 :
    pairCheck (model28.B 0 ++ [step28.q]) 9000000000000 2 11 0 1 100 12 = true := by
  rfl

theorem checkedPair28_1 :
    pairCheck (model28.B 1 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_2 :
    pairCheck (model28.B 2 ++ [step28.q]) 9000000000000 3 5 0 1 100 12 = true := by
  rfl

theorem checkedPair28_4 :
    pairCheck (model28.B 4 ++ [step28.q]) 9000000000000 1 6 0 1 100 12 = true := by
  rfl

theorem checkedPair28_5 :
    pairCheck (model28.B 5 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair28_6 :
    pairCheck (model28.B 6 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_7 :
    pairCheck (model28.B 7 ++ [step28.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair28_9 :
    pairCheck (model28.B 9 ++ [step28.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints28 (owner : Fin 10) :
    (model28.insert step28).B owner = model29.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair29_0 :
    pairCheck (model29.B 0 ++ [step29.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair29_1 :
    pairCheck (model29.B 1 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_2 :
    pairCheck (model29.B 2 ++ [step29.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair29_5 :
    pairCheck (model29.B 5 ++ [step29.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair29_6 :
    pairCheck (model29.B 6 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_7 :
    pairCheck (model29.B 7 ++ [step29.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair29_9 :
    pairCheck (model29.B 9 ++ [step29.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints29 (owner : Fin 10) :
    (model29.insert step29).B owner = model30.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair30_0 :
    pairCheck (model30.B 0 ++ [step30.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair30_1 :
    pairCheck (model30.B 1 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_4 :
    pairCheck (model30.B 4 ++ [step30.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair30_5 :
    pairCheck (model30.B 5 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair30_6 :
    pairCheck (model30.B 6 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_7 :
    pairCheck (model30.B 7 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_8 :
    pairCheck (model30.B 8 ++ [step30.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair30_9 :
    pairCheck (model30.B 9 ++ [step30.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints30 (owner : Fin 10) :
    (model30.insert step30).B owner = model31.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair31_0 :
    pairCheck (model31.B 0 ++ [step31.q]) 9000000000000 4 11 0 1 100 12 = true := by
  rfl

theorem checkedPair31_1 :
    pairCheck (model31.B 1 ++ [step31.q]) 9000000000000 1 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_4 :
    pairCheck (model31.B 4 ++ [step31.q]) 9000000000000 0 6 0 1 100 12 = true := by
  rfl

theorem checkedPair31_5 :
    pairCheck (model31.B 5 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair31_6 :
    pairCheck (model31.B 6 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_7 :
    pairCheck (model31.B 7 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_8 :
    pairCheck (model31.B 8 ++ [step31.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair31_9 :
    pairCheck (model31.B 9 ++ [step31.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints31 (owner : Fin 10) :
    (model31.insert step31).B owner = model32.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Sext310000320000
