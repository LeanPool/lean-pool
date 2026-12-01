/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Sext140000150000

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

namespace ConwaySoifer.Simplified.Certificates.Sext140000150000

open ConwaySoifer.Certificates

theorem checkedPair40_0 :
    pairCheck (model40.B 0 ++ [step40.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair40_1 :
    pairCheck (model40.B 1 ++ [step40.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair40_2 :
    pairCheck (model40.B 2 ++ [step40.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair40_4 :
    pairCheck (model40.B 4 ++ [step40.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair40_5 :
    pairCheck (model40.B 5 ++ [step40.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair40_6 :
    pairCheck (model40.B 6 ++ [step40.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair40_7 :
    pairCheck (model40.B 7 ++ [step40.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair40_9 :
    pairCheck (model40.B 9 ++ [step40.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints40 (owner : Fin 10) :
    (model40.insert step40).B owner = model41.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair41_0 :
    pairCheck (model41.B 0 ++ [step41.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair41_1 :
    pairCheck (model41.B 1 ++ [step41.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair41_2 :
    pairCheck (model41.B 2 ++ [step41.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair41_5 :
    pairCheck (model41.B 5 ++ [step41.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair41_6 :
    pairCheck (model41.B 6 ++ [step41.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair41_7 :
    pairCheck (model41.B 7 ++ [step41.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair41_9 :
    pairCheck (model41.B 9 ++ [step41.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints41 (owner : Fin 10) :
    (model41.insert step41).B owner = model42.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair42_0 :
    pairCheck (model42.B 0 ++ [step42.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair42_1 :
    pairCheck (model42.B 1 ++ [step42.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair42_2 :
    pairCheck (model42.B 2 ++ [step42.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair42_5 :
    pairCheck (model42.B 5 ++ [step42.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair42_6 :
    pairCheck (model42.B 6 ++ [step42.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair42_7 :
    pairCheck (model42.B 7 ++ [step42.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair42_9 :
    pairCheck (model42.B 9 ++ [step42.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints42 (owner : Fin 10) :
    (model42.insert step42).B owner = model43.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair43_0 :
    pairCheck (model43.B 0 ++ [step43.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair43_1 :
    pairCheck (model43.B 1 ++ [step43.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair43_2 :
    pairCheck (model43.B 2 ++ [step43.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair43_5 :
    pairCheck (model43.B 5 ++ [step43.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair43_6 :
    pairCheck (model43.B 6 ++ [step43.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair43_7 :
    pairCheck (model43.B 7 ++ [step43.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair43_8 :
    pairCheck (model43.B 8 ++ [step43.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair43_9 :
    pairCheck (model43.B 9 ++ [step43.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints43 (owner : Fin 10) :
    (model43.insert step43).B owner = model44.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair44_0 :
    pairCheck (model44.B 0 ++ [step44.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair44_1 :
    pairCheck (model44.B 1 ++ [step44.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair44_2 :
    pairCheck (model44.B 2 ++ [step44.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair44_5 :
    pairCheck (model44.B 5 ++ [step44.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair44_6 :
    pairCheck (model44.B 6 ++ [step44.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair44_7 :
    pairCheck (model44.B 7 ++ [step44.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair44_8 :
    pairCheck (model44.B 8 ++ [step44.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair44_9 :
    pairCheck (model44.B 9 ++ [step44.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints44 (owner : Fin 10) :
    (model44.insert step44).B owner = model45.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair45_0 :
    pairCheck (model45.B 0 ++ [step45.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair45_1 :
    pairCheck (model45.B 1 ++ [step45.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair45_4 :
    pairCheck (model45.B 4 ++ [step45.q]) 9000000000000 1 4 0 1 100 12 = true := by
  rfl

theorem checkedPair45_5 :
    pairCheck (model45.B 5 ++ [step45.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair45_6 :
    pairCheck (model45.B 6 ++ [step45.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair45_7 :
    pairCheck (model45.B 7 ++ [step45.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair45_8 :
    pairCheck (model45.B 8 ++ [step45.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair45_9 :
    pairCheck (model45.B 9 ++ [step45.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints45 (owner : Fin 10) :
    (model45.insert step45).B owner = model46.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair46_0 :
    pairCheck (model46.B 0 ++ [step46.q]) 9000000000000 3 8 0 1 100 12 = true := by
  rfl

theorem checkedPair46_1 :
    pairCheck (model46.B 1 ++ [step46.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair46_2 :
    pairCheck (model46.B 2 ++ [step46.q]) 9000000000000 2 4 0 1 100 12 = true := by
  rfl

theorem checkedPair46_5 :
    pairCheck (model46.B 5 ++ [step46.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair46_6 :
    pairCheck (model46.B 6 ++ [step46.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair46_7 :
    pairCheck (model46.B 7 ++ [step46.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair46_8 :
    pairCheck (model46.B 8 ++ [step46.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair46_9 :
    pairCheck (model46.B 9 ++ [step46.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints46 (owner : Fin 10) :
    (model46.insert step46).B owner = model47.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

theorem checkedPair47_0 :
    pairCheck (model47.B 0 ++ [step47.q]) 9000000000000 2 8 0 1 100 12 = true := by
  rfl

theorem checkedPair47_1 :
    pairCheck (model47.B 1 ++ [step47.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair47_3 :
    pairCheck (model47.B 3 ++ [step47.q]) 9000000000000 0 8 0 1 100 12 = true := by
  rfl

theorem checkedPair47_4 :
    pairCheck (model47.B 4 ++ [step47.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

theorem checkedPair47_5 :
    pairCheck (model47.B 5 ++ [step47.q]) 9000000000000 0 5 0 1 100 12 = true := by
  rfl

theorem checkedPair47_6 :
    pairCheck (model47.B 6 ++ [step47.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair47_7 :
    pairCheck (model47.B 7 ++ [step47.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair47_8 :
    pairCheck (model47.B 8 ++ [step47.q]) 9000000000000 0 3 0 1 100 12 = true := by
  rfl

theorem checkedPair47_9 :
    pairCheck (model47.B 9 ++ [step47.q]) 9000000000000 0 4 0 1 100 12 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints47 (owner : Fin 10) :
    (model47.insert step47).B owner = model48.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

end ConwaySoifer.Simplified.Certificates.Sext140000150000
