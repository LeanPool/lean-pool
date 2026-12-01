/-
Copyright (c) 2026 Vladislav Kuznetsov and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov, Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown160000170000
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown1600001700005

public import LeanPool.ConwaySoifer.Simplified.Certificates.ArithmeticChecks.Aown1600001700005Split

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

namespace ConwaySoifer.Simplified.Certificates.Aown160000170000

open ConwaySoifer.Certificates

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_0 :
    ExclusionHint.check (model40.B 0 ++ [step40.q]) 9000000000000
      (model40.caps 0) (model40.ord 0) 12 (.pair 5 8) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_1 :
    ExclusionHint.check (model40.B 1 ++ [step40.q]) 9000000000000
      (model40.caps 1) (model40.ord 1) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_2 :
    ExclusionHint.check (model40.B 2 ++ [step40.q]) 9000000000000
      (model40.caps 2) (model40.ord 2) 12 (.pair 1 7) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_5 :
    ExclusionHint.check (model40.B 5 ++ [step40.q]) 9000000000000
      (model40.caps 5) (model40.ord 5) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_6 :
    ExclusionHint.check (model40.B 6 ++ [step40.q]) 9000000000000
      (model40.caps 6) (model40.ord 6) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_7 :
    ExclusionHint.check (model40.B 7 ++ [step40.q]) 9000000000000
      (model40.caps 7) (model40.ord 7) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_8 :
    ExclusionHint.check (model40.B 8 ++ [step40.q]) 9000000000000
      (model40.caps 8) (model40.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair40_9 :
    ExclusionHint.check (model40.B 9 ++ [step40.q]) 9000000000000
      (model40.caps 9) (model40.ord 9) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints40 (owner : Fin 10) :
    (model40.insert step40).B owner = model41.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_0 :
    ExclusionHint.check (model41.B 0 ++ [step41.q]) 9000000000000
      (model41.caps 0) (model41.ord 0) 12 (.pair 5 8) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_1 :
    ExclusionHint.check (model41.B 1 ++ [step41.q]) 9000000000000
      (model41.caps 1) (model41.ord 1) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_2 :
    ExclusionHint.check (model41.B 2 ++ [step41.q]) 9000000000000
      (model41.caps 2) (model41.ord 2) 12 (.pair 0 7) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_3 :
    ExclusionHint.check (model41.B 3 ++ [step41.q]) 9000000000000
      (model41.caps 3) (model41.ord 3) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_4 :
    ExclusionHint.check (model41.B 4 ++ [step41.q]) 9000000000000
      (model41.caps 4) (model41.ord 4) 12 (.pair 3 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_6 :
    ExclusionHint.check (model41.B 6 ++ [step41.q]) 9000000000000
      (model41.caps 6) (model41.ord 6) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_7 :
    ExclusionHint.check (model41.B 7 ++ [step41.q]) 9000000000000
      (model41.caps 7) (model41.ord 7) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_8 :
    ExclusionHint.check (model41.B 8 ++ [step41.q]) 9000000000000
      (model41.caps 8) (model41.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair41_9 :
    ExclusionHint.check (model41.B 9 ++ [step41.q]) 9000000000000
      (model41.caps 9) (model41.ord 9) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints41 (owner : Fin 10) :
    (model41.insert step41).B owner = model42.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan42Owner0Part1Checks0Verification :
    fan42Owner0Part0.check (model42.B 0 ++ [step42.q]) 9000000000000
      (model42.caps 0) 0 1 100 12
      ([-630000000000], [5895000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair42_1 :
    ExclusionHint.check (model42.B 1 ++ [step42.q]) 9000000000000
      (model42.caps 1) (model42.ord 1) 12 (.pair 1 3) 0 1 100 = true := by
  rfl

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan42Owner2Part0Verification :
    fan42Owner2Part0.check (model42.B 2 ++ [step42.q]) 9000000000000
      (model42.caps 2) 0 1 100 12
      ([435000000000], [7125000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair42_4 :
    ExclusionHint.check (model42.B 4 ++ [step42.q]) 9000000000000
      (model42.caps 4) (model42.ord 4) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair42_5 :
    ExclusionHint.check (model42.B 5 ++ [step42.q]) 9000000000000
      (model42.caps 5) (model42.ord 5) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair42_6 :
    ExclusionHint.check (model42.B 6 ++ [step42.q]) 9000000000000
      (model42.caps 6) (model42.ord 6) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair42_7 :
    ExclusionHint.check (model42.B 7 ++ [step42.q]) 9000000000000
      (model42.caps 7) (model42.ord 7) 12 (.pair 1 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair42_8 :
    ExclusionHint.check (model42.B 8 ++ [step42.q]) 9000000000000
      (model42.caps 8) (model42.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair42_9 :
    ExclusionHint.check (model42.B 9 ++ [step42.q]) 9000000000000
      (model42.caps 9) (model42.ord 9) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints42 (owner : Fin 10) :
    (model42.insert step42).B owner = model43.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair43_1 :
    ExclusionHint.check (model43.B 1 ++ [step43.q]) 9000000000000
      (model43.caps 1) (model43.ord 1) 12 (.pair 1 3) 0 1 100 = true := by
  rfl

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan43Owner2Part1Checks0Verification :
    fan43Owner2Part0.check (model43.B 2 ++ [step43.q]) 9000000000000
      (model43.caps 2) 0 1 100 12
      ([0, -9000000000000], [3375000000000]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan43Owner3Part0Verification :
    fan43Owner3Part0.check (model43.B 3 ++ [step43.q]) 9000000000000
      (model43.caps 3) 0 1 100 12
      ([5820000000000], [210000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair43_4 :
    ExclusionHint.check (model43.B 4 ++ [step43.q]) 9000000000000
      (model43.caps 4) (model43.ord 4) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair43_5 :
    ExclusionHint.check (model43.B 5 ++ [step43.q]) 9000000000000
      (model43.caps 5) (model43.ord 5) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair43_6 :
    ExclusionHint.check (model43.B 6 ++ [step43.q]) 9000000000000
      (model43.caps 6) (model43.ord 6) 12 (.pair 1 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair43_7 :
    ExclusionHint.check (model43.B 7 ++ [step43.q]) 9000000000000
      (model43.caps 7) (model43.ord 7) 12 (.pair 1 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair43_8 :
    ExclusionHint.check (model43.B 8 ++ [step43.q]) 9000000000000
      (model43.caps 8) (model43.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair43_9 :
    ExclusionHint.check (model43.B 9 ++ [step43.q]) 9000000000000
      (model43.caps 9) (model43.ord 9) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints43 (owner : Fin 10) :
    (model43.insert step43).B owner = model44.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair44_1 :
    ExclusionHint.check (model44.B 1 ++ [step44.q]) 9000000000000
      (model44.caps 1) (model44.ord 1) 12 (.pair 1 3) 0 1 100 = true := by
  rfl

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan44Owner2Part7Checks0Verification :
    fan44Owner2Part0.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 0 4464 2064600 12
      ([-1440000000000, -9000000000000], [9000000000000, 0]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan44Owner2Part7Checks2Verification :
    fan44Owner2Part2.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 4464 7533 2064600 12
      ([-45000000000, -9000000000000], [480000000000, 0]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan44Owner2Part7Checks4Verification :
    fan44Owner2Part4.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 7533 10619 2064600 12
      ([-1005000000000, -9000000000000], [8565000000000, 9000000000000]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan44Owner2Part7Checks6Verification :
    fan44Owner2Part6.check (model44.B 2 ++ [step44.q]) 9000000000000
      (model44.caps 2) 287 558 55800 12
      ([-210000000000, -9000000000000], [6690000000000, 9000000000000]) = true := by
  decide +kernel

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan44Owner3Part0Verification :
    fan44Owner3Part0.check (model44.B 3 ++ [step44.q]) 9000000000000
      (model44.caps 3) 0 1 100 12
      ([7815000000000], [0, 9000000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair44_4 :
    ExclusionHint.check (model44.B 4 ++ [step44.q]) 9000000000000
      (model44.caps 4) (model44.ord 4) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair44_5 :
    ExclusionHint.check (model44.B 5 ++ [step44.q]) 9000000000000
      (model44.caps 5) (model44.ord 5) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair44_6 :
    ExclusionHint.check (model44.B 6 ++ [step44.q]) 9000000000000
      (model44.caps 6) (model44.ord 6) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair44_7 :
    ExclusionHint.check (model44.B 7 ++ [step44.q]) 9000000000000
      (model44.caps 7) (model44.ord 7) 12 (.pair 1 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair44_8 :
    ExclusionHint.check (model44.B 8 ++ [step44.q]) 9000000000000
      (model44.caps 8) (model44.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair44_9 :
    ExclusionHint.check (model44.B 9 ++ [step44.q]) 9000000000000
      (model44.caps 9) (model44.ord 9) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints44 (owner : Fin 10) :
    (model44.insert step44).B owner = model45.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan45Owner0Part1Checks0Verification :
    fan45Owner0Part0.check (model45.B 0 ++ [step45.q]) 9000000000000
      (model45.caps 0) 0 1 100 12
      ([-1185000000000], [8895000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair45_1 :
    ExclusionHint.check (model45.B 1 ++ [step45.q]) 9000000000000
      (model45.caps 1) (model45.ord 1) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair45_2 :
    ExclusionHint.check (model45.B 2 ++ [step45.q]) 9000000000000
      (model45.caps 2) (model45.ord 2) 12 (.pair 0 7) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair45_3 :
    ExclusionHint.check (model45.B 3 ++ [step45.q]) 9000000000000
      (model45.caps 3) (model45.ord 3) 12 (.pair 3 5) 0 1 100 = true := by
  rfl

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan45Owner4Part0Verification :
    fan45Owner4Part0.check (model45.B 4 ++ [step45.q]) 9000000000000
      (model45.caps 4) 0 1 100 12
      ([6375000000000], [915000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair45_7 :
    ExclusionHint.check (model45.B 7 ++ [step45.q]) 9000000000000
      (model45.caps 7) (model45.ord 7) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair45_8 :
    ExclusionHint.check (model45.B 8 ++ [step45.q]) 9000000000000
      (model45.caps 8) (model45.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair45_9 :
    ExclusionHint.check (model45.B 9 ++ [step45.q]) 9000000000000
      (model45.caps 9) (model45.ord 9) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints45 (owner : Fin 10) :
    (model45.insert step45).B owner = model46.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan46Owner0Part1Checks0Verification :
    fan46Owner0Part0.check (model46.B 0 ++ [step46.q]) 9000000000000
      (model46.caps 0) 0 1 100 12
      ([-780000000000], [5625000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair46_1 :
    ExclusionHint.check (model46.B 1 ++ [step46.q]) 9000000000000
      (model46.caps 1) (model46.ord 1) 12 (.pair 2 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair46_2 :
    ExclusionHint.check (model46.B 2 ++ [step46.q]) 9000000000000
      (model46.caps 2) (model46.ord 2) 12 (.pair 0 7) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair46_3 :
    ExclusionHint.check (model46.B 3 ++ [step46.q]) 9000000000000
      (model46.caps 3) (model46.ord 3) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair46_4 :
    ExclusionHint.check (model46.B 4 ++ [step46.q]) 9000000000000
      (model46.caps 4) (model46.ord 4) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Verify the orientation-fan tail for this checkpoint. -/
theorem checkedFan46Owner5Part0Verification :
    fan46Owner5Part0.check (model46.B 5 ++ [step46.q]) 9000000000000
      (model46.caps 5) 0 1 100 12
      ([7560000000000, -9000000000000], [165000000000, 9000000000000]) = true := by
  decide +kernel

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair46_7 :
    ExclusionHint.check (model46.B 7 ++ [step46.q]) 9000000000000
      (model46.caps 7) (model46.ord 7) 12 (.pair 1 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair46_8 :
    ExclusionHint.check (model46.B 8 ++ [step46.q]) 9000000000000
      (model46.caps 8) (model46.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair46_9 :
    ExclusionHint.check (model46.B 9 ++ [step46.q]) 9000000000000
      (model46.caps 9) (model46.ord 9) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints46 (owner : Fin 10) :
    (model46.insert step46).B owner = model47.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair47_0 :
    ExclusionHint.check (model47.B 0 ++ [step47.q]) 9000000000000
      (model47.caps 0) (model47.ord 0) 12 (.pair 0 9) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair47_1 :
    ExclusionHint.check (model47.B 1 ++ [step47.q]) 9000000000000
      (model47.caps 1) (model47.ord 1) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair47_2 :
    ExclusionHint.check (model47.B 2 ++ [step47.q]) 9000000000000
      (model47.caps 2) (model47.ord 2) 12 (.pair 0 7) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair47_3 :
    ExclusionHint.check (model47.B 3 ++ [step47.q]) 9000000000000
      (model47.caps 3) (model47.ord 3) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair47_4 :
    ExclusionHint.check (model47.B 4 ++ [step47.q]) 9000000000000
      (model47.caps 4) (model47.ord 4) 12 (.pair 0 5) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair47_7 :
    ExclusionHint.check (model47.B 7 ++ [step47.q]) 9000000000000
      (model47.caps 7) (model47.ord 7) 12 (.pair 0 4) 0 1 100 = true := by
  rfl

/-- Check the distance witness for this owner and checkpoint. -/
theorem checkedPair47_8 :
    ExclusionHint.check (model47.B 8 ++ [step47.q]) 9000000000000
      (model47.caps 8) (model47.ord 8) 12 (.pair 0 3) 0 1 100 = true := by
  rfl

/-- Check the mandatory point lists after inserting the forced point. -/
theorem checkedPoints47 (owner : Fin 10) :
    (model47.insert step47).B owner = model48.B owner := by
  fin_cases owner <;> (as_aux_lemma => rfl)


/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness40Owner4 : ExclusionHint :=
    (.witnessedFan (.next ([5250000000000], [480000000000]) (some (3, 0, 2))
      (some (3, 1, 2)) (.next ([6375000000000], [915000000000]) (some (3, 1, 2)) (some (3, 1, 2))
      (.next ([3720000000000], [2010000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next
      ([2145000000000], [1650000000000]) (some (3, 1, 2)) (some (3, 1, 2)) (.next ([1485000000000],
      [1500000000000]) (some (3, 1, 2)) (some (3, 1, 5)) (.next ([3600000000000], [4275000000000])
      (some (3, 1, 5)) (some (3, 1, 5)) (.next ([2070000000000], [5805000000000]) (some (3, 1, 5))
      (some (3, 1, 5)) (.next ([960000000000, 9000000000000], [4290000000000, -9000000000000]) (some
      (3, 1, 5)) (some (3, 1, 5)) (.next ([615000000000], [4320000000000, -9000000000000]) (some (3,
      1, 5)) (some (3, 1, 5)) (.next ([645000000000], [4635000000000]) (some (3, 1, 5)) (some (4, 1,
      5)) (.next ([615000000000], [5760000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([0],
      [1530000000000]) (some (4, 1, 5)) (some (4, 1, 5)) (.next ([-480000000000], [5730000000000])
      (some (0, 1, 5)) (some (0, 1, 5)) (.next ([-915000000000], [7290000000000]) (some (0, 1, 5))
      (some (0, 1, 5)) (.next ([-2010000000000], [5730000000000]) (some (0, 1, 5)) (some (0, 1, 5))
      (.next ([-1650000000000], [3795000000000]) (some (0, 1, 5)) (some (0, 2, 5)) (.next
      ([-1500000000000], [2985000000000]) (some (0, 2, 5)) (some (0, 2, 5)) (.next
      ([-4275000000000], [7875000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-5805000000000], [7875000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-4290000000000,
      9000000000000], [5250000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-4320000000000,
      9000000000000], [4935000000000, -9000000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-4635000000000], [5280000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next
      ([-5760000000000], [6375000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.terminal (some (0, 2,
      3)) (some (0, 2, 3)) (some (0, 2, 3)))))))))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness45Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([5190000000000, 9000000000000], [720000000000,
      -9000000000000]) (some (4, 1, 2)) (some (4, 1, 3)) (.next ([7665000000000], [1335000000000])
      (some (4, 1, 3)) (some (4, 1, 3)) (.next ([3750000000000], [2160000000000]) (some (4, 1, 3))
      (some (4, 1, 3)) (.next ([1755000000000], [5085000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([1980000000000], [7020000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([1440000000000, 9000000000000], [5685000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([225000000000], [1935000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([105000000000,
      9000000000000], [7560000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([0,
      0], [1440000000000, 9000000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next ([-720000000000,
      9000000000000], [5910000000000]) (some (4, 1, 3)) (some (4, 2, 3)) (.next ([-1335000000000],
      [9000000000000]) (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-2160000000000], [5910000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-5085000000000], [6840000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-7020000000000], [9000000000000]) (some (4, 2, 3)) (some (4, 2, 3))
      (.next ([-5685000000000, 0], [7125000000000, 9000000000000]) (some (4, 2, 3)) (some (4, 2, 4))
      (.next ([-1935000000000], [2160000000000]) (some (4, 2, 4)) (some (4, 2, 4)) (.next
      ([-7560000000000, 9000000000000], [7665000000000]) (some (4, 2, 4)) (some (4, 2, 4))
      (.terminal (some (1, 2, 4)) (some (1, 2, 4)) (some (1, 2, 4)))))))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness47Owner6 : ExclusionHint :=
    (.witnessedFan (.next ([3915000000000], [2850000000000]) (some (0, 4,
      2)) (some (0, 4, 3)) (.next ([4875000000000], [4725000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([960000000000, 0], [2475000000000, -9000000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([2040000000000], [5685000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([1440000000000, 9000000000000], [5685000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next
      ([960000000000], [3915000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([0],
      [7725000000000]) (some (0, 1, 3)) (some (0, 1, 3)) (.next ([-2850000000000], [6765000000000])
      (some (0, 1, 3)) (some (0, 2, 3)) (.next ([-4725000000000], [9600000000000]) (some (0, 2, 3))
      (some (4, 2, 3)) (.next ([-2475000000000, 9000000000000], [3435000000000, -9000000000000])
      (some (4, 2, 3)) (some (4, 2, 3)) (.next ([-5685000000000], [7725000000000]) (some (4, 2, 3))
      (some (4, 2, 3)) (.next ([-5685000000000, 0], [7125000000000, 9000000000000]) (some (4, 2, 0))
      (some (4, 2, 0)) (.next ([-3915000000000], [4875000000000]) (some (4, 2, 0)) (some (4, 2, 0))
      (.terminal (some (4, 2, 0)) (some (4, 2, 0)) (some (4, 2, 0)))))))))))))))))

/-- Exact orientation-fan witness for this checkpoint. -/
@[expose] def orientationWitness47Owner9 : ExclusionHint :=
    (.witnessedFan (.next ([2625000000000], [615000000000]) (some (4, 0, 1))
      (some (4, 1, 2)) (.next ([1185000000000, -9000000000000], [615000000000]) (some (4, 1, 2))
      (some (4, 1, 2)) (.next ([5085000000000, 0], [3435000000000, -9000000000000]) (some (4, 1, 2))
      (some (4, 1, 3)) (.next ([5085000000000], [4875000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([3645000000000, -9000000000000], [4875000000000]) (some (4, 1, 3)) (some (4, 1, 3))
      (.next ([2460000000000], [4260000000000]) (some (4, 1, 3)) (some (4, 1, 3)) (.next
      ([825000000000, 9000000000000], [1800000000000, -9000000000000]) (some (4, 1, 3)) (some (4, 1,
      4)) (.next ([0, 0], [1440000000000, 9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next
      ([-615000000000], [3240000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-615000000000],
      [1800000000000, -9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next ([-3435000000000,
      9000000000000], [8520000000000, -9000000000000]) (some (4, 1, 4)) (some (4, 1, 4)) (.next
      ([-4875000000000], [9960000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-4875000000000], [8520000000000, -9000000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next
      ([-4260000000000], [6720000000000]) (some (0, 1, 4)) (some (0, 1, 4)) (.next ([-1800000000000,
      9000000000000], [2625000000000, 0]) (some (0, 1, 4)) (some (0, 1, 4)) (.terminal (some (0, 1,
      4)) (some (0, 1, 4)) (some (0, 1, 4)))))))))))))))))))

end ConwaySoifer.Simplified.Certificates.Aown160000170000
