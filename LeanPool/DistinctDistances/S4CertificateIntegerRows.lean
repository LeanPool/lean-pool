/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DistinctDistances.S4CertificateSharedEntries

/-!
# Integer replay of short certificate rows

The grid comparisons in monotonicity rows follow from one check of the fixed grid.
Several other row families have fixed integer coefficients after clearing denominators.
-/

namespace Esgk.S4

open FarkasPackedCheck

private theorem certificateGridMono : params.gridMono (params.ng - 1) 0 = true := by
  s4_check_equality

private theorem certificateSq_le {i j : Nat} (ordered : i ≤ j) (valid : j < params.ng) :
    params.sq i ≤ params.sq j := by
  induction j with
  | zero =>
    rw [Nat.eq_zero_of_le_zero ordered]
  | succ j ih =>
    rcases ordered.eq_or_lt with rfl | ordered
    · exact le_rfl
    have adjacent : params.sq j ≤ params.sq (j + 1) := by
      simpa only [Nat.zero_add] using params.sq_le_of_gridMono certificateGridMono j (by omega)
    exact (ih (by omega) (by omega)).trans adjacent

-- Every band begins at a threshold at least as large as grid index 1121.
private theorem stepL0_at_first_band : Params.stepL0 (params.sq 1121) = true := by
  s4_check_equality

private theorem stepL0_of_band_index {i : Nat} (first : 1121 ≤ i) (valid : i < params.ng) :
    Params.stepL0 (params.sq i) = true := by
  have atFirst := stepL0_at_first_band
  unfold Params.stepL0 at atFirst ⊢
  exact decide_eq_true ((of_decide_eq_true atFirst).trans
    (mul_le_mul_of_nonneg_left (certificateSq_le first valid) (by norm_num [sig])))

/-- Build the frequently used short rows directly in signed integer form. -/
@[expose] public noncomputable def integerCertificateRow (lower upper : ℚ) : Tag → Option Row
  | .amono i j =>
    if i ≤ j ∧ j < params.ng then some ⟨[(aVar i, 1)], [(aVar j, 1)], 0⟩
    else buildIntWithSharedDenominator params lower upper (.amono i j)
  | .xmono i j =>
    if i ≤ j ∧ j < params.ng then
      some ⟨[(rVar i, 3), (aVar j, 1)], [(aVar i, 1), (rVar j, 3)], 0⟩
    else buildIntWithSharedDenominator params lower upper (.xmono i j)
  | .xpos i => (params.rowXpos i).map fun _ ↦ ⟨[(aVar i, 1)], [(rVar i, 3)], 0⟩
  | .xleq i => (params.rowXleq i).map fun _ ↦
    ⟨[(rVar i, 3)], [(aVar i, 1), (params.dV, 3), (params.eV, 1)], -1⟩
  | .ab2 b =>
    if b < params.nb ∧ params.bLo b ≤ params.bHi b ∧ params.bHi b < params.ng ∧
        1121 ≤ params.bLam b ∧ params.bLam b < params.ng then
      some ⟨[(params.wV b, 3), (aVar (params.bLo b), 4)], [(aVar (params.bHi b), 4)], 0⟩
    else buildIntWithSharedDenominator params lower upper (.ab2 b)
  | tag => buildIntWithSharedDenominator params lower upper tag

private theorem integerRow_eq (lower upper : ℚ) (tag : Tag) :
    integerCertificateRow lower upper tag =
      buildIntWithSharedDenominator params lower upper tag := by
  cases tag
  case amono i j =>
    rw [integerCertificateRow]
    split
    next accepted =>
      have leftOK : Nat.blt i params.ng = true := Nat.blt_eq.mpr (accepted.1.trans_lt accepted.2)
      have rightOK : Nat.blt j params.ng = true := Nat.blt_eq.mpr accepted.2
      simp only [buildIntWithSharedDenominator, Params.build, Params.rowAmono, Params.ok,
        leftOK, rightOK, decide_eq_true (certificateSq_le accepted.1 accepted.2), Bool.true_and,
        ↓reduceIte]
      symm
      s4_check_equality
    next _ => rfl
  case xmono i j =>
    rw [integerCertificateRow]
    split
    next accepted =>
      have leftOK : Nat.blt i params.ng = true := Nat.blt_eq.mpr (accepted.1.trans_lt accepted.2)
      have rightOK : Nat.blt j params.ng = true := Nat.blt_eq.mpr accepted.2
      simp only [buildIntWithSharedDenominator, Params.build, Params.rowXmono, Params.ok,
        leftOK, rightOK, decide_eq_true (certificateSq_le accepted.1 accepted.2), Bool.true_and,
        ↓reduceIte]
      symm
      s4_check_equality
    next _ => rfl
  case xpos i =>
    simp only [integerCertificateRow, buildIntWithSharedDenominator, Params.build, Params.rowXpos]
    split
    · symm
      s4_check_equality
    · rfl
  case xleq i =>
    simp only [integerCertificateRow, buildIntWithSharedDenominator, Params.build, Params.rowXleq]
    split
    · symm
      s4_check_equality
    · rfl
  case ab2 b =>
    rw [integerCertificateRow]
    split
    next accepted =>
      obtain ⟨band, ordered, high, threshold, thresholdValid⟩ := accepted
      have bandOK : params.okB b = true := Nat.blt_eq.mpr band
      have lowerOK : Nat.blt (params.bLo b) params.ng = true :=
        Nat.blt_eq.mpr (ordered.trans_lt high)
      simp only [buildIntWithSharedDenominator, Params.build, Params.rowAB2, Params.ok,
        bandOK, lowerOK, Nat.blt_eq.mpr high, stepL0_of_band_index threshold
          thresholdValid, decide_eq_true (certificateSq_le ordered high), Bool.true_and, ↓reduceIte]
      symm
      s4_check_equality
    next _ => rfl
  all_goals rfl

/-- Replay using the same rows, with fixed coefficients built directly as integers. -/
@[expose] public noncomputable def replayIntegerRows (lower upper : ℚ) (rows : WTree Tag) :
    PackedSummary :=
  replaySummary 256 params.box (integerCertificateRow lower upper) rows

/-- A summary computed using the integer row builder certifies the original replay. -/
public theorem replaySummary_eq_of_integerRows {lower upper : ℚ} {rows : WTree Tag}
    {summary : PackedSummary} (verified : replayIntegerRows lower upper rows = summary) :
    replaySummary 256 params.box (buildIntWithSharedDenominator params lower upper) rows =
      summary := by
  rw [← show integerCertificateRow lower upper = _ from funext (integerRow_eq lower upper)]
  exact verified

/-- Use the short integer rows together with the existing shared entry and long-row replay. -/
@[expose] public noncomputable def replaySharedIntegerLeaf (lower upper : ℚ) (weight : Nat)
    (tag : Tag) : PackedSummary :=
  match tag with
  | .amono _ _ | .xmono _ _ | .xpos _ | .xleq _ | .ab2 _ =>
    rowSummaryWithSharedEntries weight (integerCertificateRow lower upper tag)
  | _ => replayLeafWithSharedEntries lower upper weight tag

private theorem replaySharedIntegerLeaf_eq (lower upper : ℚ) (weight : Nat) (tag : Tag) :
    replaySharedIntegerLeaf lower upper weight tag =
      replayLeafWithSharedEntries lower upper weight tag := by
  cases tag
  all_goals first
    | rfl
    | change rowSummaryWithSharedEntries weight (integerCertificateRow lower upper _) = _
      rw [integerRow_eq]
      rfl

/-- Replay with direct integer coefficients for short rows and shared computation for other rows. -/
@[expose] public noncomputable def replaySharedIntegerRows (lower upper : ℚ) (rows : WTree Tag) :
    PackedSummary :=
  rows.rec (motive := fun _ ↦ PackedSummary) (replaySharedIntegerLeaf lower upper)
    (fun _ _ left right ↦ left.combine right)

/-- Combine independent integer-replay checks for the children of a certificate node. -/
public theorem replaySharedIntegerRows_of_children {lower upper : ℚ} {rows left right : WTree Tag}
    {summary leftSummary rightSummary : PackedSummary} (split : rows = .node left right)
    (leftChecked : replaySharedIntegerRows lower upper left = leftSummary)
    (rightChecked : replaySharedIntegerRows lower upper right = rightSummary)
    (combined : leftSummary.combine rightSummary = summary) :
    replaySharedIntegerRows lower upper rows = summary := by
  subst rows
  exact (congrArg₂ PackedSummary.combine leftChecked rightChecked).trans combined

/-- A checked integer replay gives the shared-entry summary. -/
public theorem replaySummaryWithSharedEntries_eq_of_integerRows {lower upper : ℚ}
    {rows : WTree Tag} {summary : PackedSummary}
    (verified : replaySharedIntegerRows lower upper rows = summary) :
    replaySummaryWithSharedEntries lower upper rows = summary := by
  have same (tree : WTree Tag) : replaySharedIntegerRows lower upper tree =
      replaySummaryWithSharedEntries lower upper tree :=
    tree.rec (motive := fun node ↦
      replaySharedIntegerRows lower upper node = replaySummaryWithSharedEntries lower upper node)
      (replaySharedIntegerLeaf_eq lower upper)
      (fun _ _ left right ↦ congrArg₂ PackedSummary.combine left right)
  exact (same rows).symm.trans verified

/-- Verify a packed integer replay using `depth` splits along the right spine.
The kernel checks each resulting subtree and each join separately. -/
macro "s4_verify_integer_replay " verified:ident ", " caseIndex:num ", "
    rows:ident ", " summary:ident ", " depth:num : command => do
  let upperIndex := Lean.Syntax.mkNumLit (toString (caseIndex.getNat + 1))
  let lower ← `(term| caseY.get $caseIndex)
  let upper ← `(term| caseY.get $upperIndex)
  let rec verify (checked rows summary : Lean.Ident) :
      Nat → Lean.MacroM (Lean.TSyntax `command)
    | 0 =>
      `(private theorem $checked : replaySharedIntegerRows $lower $upper $rows = $summary := by
          s4_check_equality)
    | remaining + 1 => do
      let childName (suffix : String) := Lean.mkIdentFrom rows (rows.getId.appendAfter suffix)
      let leftRows := childName "LeftRows"
      let rightRows := childName "RightRows"
      let leftSummary := childName "LeftSummary"
      let rightSummary := childName "RightSummary"
      let leftChecked := childName "LeftChecked"
      let rightChecked := childName "RightChecked"
      let combined := childName "Combined"
      let leftCheck ← verify leftChecked leftRows leftSummary 0
      let rightCheck ← verify rightChecked rightRows rightSummary remaining
      `(private noncomputable def $leftRows : WTree Tag := s4_subtree% $rows 1 0
        private noncomputable def $rightRows : WTree Tag := s4_subtree% $rows 1 1
        private noncomputable def $leftSummary : PackedSummary := s4_summary% $caseIndex, $leftRows
        private noncomputable def $rightSummary : PackedSummary :=
          s4_summary% $caseIndex, $rightRows
        $leftCheck:command
        $rightCheck:command
        private theorem $combined :
            PackedSummary.combine $leftSummary $rightSummary = $summary := by
          s4_check_equality
        private theorem $checked :
            replaySharedIntegerRows $lower $upper $rows = $summary := by
          as_aux_lemma =>
            exact replaySharedIntegerRows_of_children
              (rfl : $rows = .node $leftRows $rightRows) $leftChecked $rightChecked $combined)
  verify verified rows summary depth.getNat

end Esgk.S4
