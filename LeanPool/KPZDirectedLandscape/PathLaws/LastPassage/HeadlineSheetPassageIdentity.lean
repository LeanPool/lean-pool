/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField

/-! # Headline sheet passage identity -/

@[expose] public section

open PathLaws
open PathLaws.DL.Draft

namespace PathLaws.DL

/-- DOV T:intro-sheet and E:Sn: on ordered physical endpoints, the literal
last-passage value is recovered from the preliminary sheet and its coupling
error after the sheet terms cancel. -/
theorem airySheet_literal_passage_identity {n : ℕ}
    (B : RowProfiles n) (S : C(ℝ × ℝ, ℝ)) :
    airySheetCouplingIdentity B S (preliminaryAirySheet B - S) := by
  intro x y hxy
  -- Read the preliminary sheet at the same ordered physical endpoints.
  have hread := preliminaryAirySheet_apply B x y hxy
  -- The sheet plus its error reduces pointwise to the preliminary sheet.
  have hcancel : (S + (preliminaryAirySheet B - S)) (x, y) =
      preliminaryAirySheet B (x, y) := by
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply]
    ring
  rw [hcancel, hread]
  -- The inverse height factor cancels the preliminary-sheet scale.
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hNdef : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = N := rfl
  simp only [hNdef]
  have hN : 0 < (N : ℝ) := by positivity
  have hscale : rescaledMelonScale N = (N : ℝ) ^ ((1 : ℝ) / 6) := rfl
  have hinv : (N : ℝ) ^ (-(1 / 6 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hN]
    norm_num
  have hinv' : (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
    calc
      _ = (N : ℝ) ^ (-(1 / 6 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 6) := mul_comm _ _
      _ = 1 := hinv
  rw [hscale]
  linear_combination -(hinv' *
    (lastPassage B ⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), hxy⟩ -
      2 * Real.sqrt (N : ℝ) - 2 * (y - x) * (N : ℝ) ^ ((1 : ℝ) / 6)))

end PathLaws.DL

end
