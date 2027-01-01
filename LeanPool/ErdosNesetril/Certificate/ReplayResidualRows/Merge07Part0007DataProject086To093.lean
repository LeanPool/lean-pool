/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice074

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/


@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  31617).take 449) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 61 + 385)).take 449 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 61 385 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 63)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage061.rows ++
      (Merge06Part0014DataPage062.rows ++ remaining)).drop 385).take 449) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage061.rows ++
    Merge06Part0014DataPage062.rows) remaining 385 449 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage061.rows_length,
      Merge06Part0014DataPage062.rows_length, Nat.reduceAdd] using
      (show 385 + 449 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  43453).take 442) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 84 + 445)).take 442 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 84 445 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 86)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage084.rows ++
      (Merge05Part0030DataPage085.rows ++ remaining)).drop 445).take 442) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage084.rows ++
    Merge05Part0030DataPage085.rows) remaining 445 442 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage084.rows_length,
      Merge05Part0030DataPage085.rows_length, Nat.reduceAdd] using
      (show 445 + 442 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 891
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 31617).take 449)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 43453).take 442) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 891) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  32066).take 464) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 62 + 322)).take 464 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 62 322 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 64)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage062.rows ++
      (Merge06Part0014DataPage063.rows ++ remaining)).drop 322).take 464) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage062.rows ++
    Merge06Part0014DataPage063.rows) remaining 322 464 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage062.rows_length,
      Merge06Part0014DataPage063.rows_length, Nat.reduceAdd] using
      (show 322 + 464 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  43895).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 85 + 375)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 85 375 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 87)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage085.rows ++
      (Merge05Part0030DataPage086.rows ++ remaining)).drop 375).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage085.rows ++
    Merge05Part0030DataPage086.rows) remaining 375 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage085.rows_length,
      Merge05Part0030DataPage086.rows_length, Nat.reduceAdd] using
      (show 375 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 32066).take 464)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 43895).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  32530).take 462) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 63 + 274)).take 462 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 63 274 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 65)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage063.rows ++
      (Merge06Part0014DataPage064.rows ++ remaining)).drop 274).take 462) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage063.rows ++
    Merge06Part0014DataPage064.rows) remaining 274 462 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage063.rows_length,
      Merge06Part0014DataPage064.rows_length, Nat.reduceAdd] using
      (show 274 + 462 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  44407).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 86 + 375)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 86 375 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 88)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage086.rows ++
      (Merge05Part0030DataPage087.rows ++ remaining)).drop 375).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage086.rows ++
    Merge05Part0030DataPage087.rows) remaining 375 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage086.rows_length,
      Merge05Part0030DataPage087.rows_length, Nat.reduceAdd] using
      (show 375 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 32530).take 462)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 44407).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  32992).take 454) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 64 + 224)).take 454 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 64 224 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 66)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage064.rows ++
      (Merge06Part0014DataPage065.rows ++ remaining)).drop 224).take 454) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage064.rows ++
    Merge06Part0014DataPage065.rows) remaining 224 454 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage064.rows_length,
      Merge06Part0014DataPage065.rows_length, Nat.reduceAdd] using
      (show 224 + 454 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  44919).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 87 + 375)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 87 375 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 89)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage087.rows ++
      (Merge05Part0030DataPage088.rows ++ remaining)).drop 375).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage087.rows ++
    Merge05Part0030DataPage088.rows) remaining 375 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage087.rows_length,
      Merge05Part0030DataPage088.rows_length, Nat.reduceAdd] using
      (show 375 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 32992).take 454)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 44919).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  33446).take 454) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 65 + 166)).take 454 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 65 166 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 67)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage065.rows ++
      (Merge06Part0014DataPage066.rows ++ remaining)).drop 166).take 454) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage065.rows ++
    Merge06Part0014DataPage066.rows) remaining 166 454 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage065.rows_length,
      Merge06Part0014DataPage066.rows_length, Nat.reduceAdd] using
      (show 166 + 454 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  45431).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 88 + 375)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 88 375 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 90)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage088.rows ++
      (Merge05Part0030DataPage089.rows ++ remaining)).drop 375).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage088.rows ++
    Merge05Part0030DataPage089.rows) remaining 375 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage088.rows_length,
      Merge05Part0030DataPage089.rows_length, Nat.reduceAdd] using
      (show 375 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 33446).take 454)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 45431).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  33900).take 491) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 66 + 108)).take 491 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 66 108 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 68)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage066.rows ++
      (Merge06Part0014DataPage067.rows ++ remaining)).drop 108).take 491) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage066.rows ++
    Merge06Part0014DataPage067.rows) remaining 108 491 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage066.rows_length,
      Merge06Part0014DataPage067.rows_length, Nat.reduceAdd] using
      (show 108 + 491 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  45943).take 262) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 89 + 375)).take 262 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 89 375 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 91)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage089.rows ++
      (Merge05Part0030DataPage090.rows ++ remaining)).drop 375).take 262) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage089.rows ++
    Merge05Part0030DataPage090.rows) remaining 375 262 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage089.rows_length,
      Merge05Part0030DataPage090.rows_length, Nat.reduceAdd] using
      (show 375 + 262 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 753
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 33900).take 491)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 45943).take 262) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 753) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  34391).take 487) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 67 + 87)).take 487 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 67 87 (by decide)]
  rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  46205).take 382) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 90 + 125)).take 382 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 90 125 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 91)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage090.rows ++ remaining).drop 125).take 382) = _
  refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage090.rows
    remaining 125 382 ?_).trans ?_
  · simpa only [Merge05Part0030DataPage090.rows_length] using
      (show 125 + 382 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 869
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 34391).take 487)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 46205).take 382) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 869) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  34878).take 252) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 68 + 62)).take 252 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 68 62 (by decide)]
  rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  46587).take 24) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 90 + 507)).take 24 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 90 507 (by decide)]
  rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 276
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 34878).take 252)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 46587).take 24) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 276) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093
end
