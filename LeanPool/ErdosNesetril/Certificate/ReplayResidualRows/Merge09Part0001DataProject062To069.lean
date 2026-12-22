/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice007

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  24259).take 449) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 47 + 195)).take 449 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 47 195 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 49)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage047.rows ++
      (Merge08Part0002DataPage048.rows ++ remaining)).drop 195).take 449) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage047.rows ++
    Merge08Part0002DataPage048.rows) remaining 195 449 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage047.rows_length,
      Merge08Part0002DataPage048.rows_length, Nat.reduceAdd] using
      (show 195 + 449 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  31744).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 62 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 62 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 63)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage062.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage062.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage062.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 961
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 24259).take 449)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 31744).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 961) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  24708).take 512) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 48 + 132)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 48 132 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 50)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage048.rows ++
      (Merge08Part0002DataPage049.rows ++ remaining)).drop 132).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage048.rows ++
    Merge08Part0002DataPage049.rows) remaining 132 512 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage048.rows_length,
      Merge08Part0002DataPage049.rows_length, Nat.reduceAdd] using
      (show 132 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  32256).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 63 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 63 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 64)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage063.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage063.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage063.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 24708).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 32256).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  25220).take 512) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 49 + 132)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 49 132 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 51)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage049.rows ++
      (Merge08Part0002DataPage050.rows ++ remaining)).drop 132).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage049.rows ++
    Merge08Part0002DataPage050.rows) remaining 132 512 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage049.rows_length,
      Merge08Part0002DataPage050.rows_length, Nat.reduceAdd] using
      (show 132 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  32768).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 64 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 64 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 65)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage064.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage064.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage064.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 25220).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 32768).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  25732).take 481) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 50 + 132)).take 481 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 50 132 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 52)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage050.rows ++
      (Merge08Part0002DataPage051.rows ++ remaining)).drop 132).take 481) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage050.rows ++
    Merge08Part0002DataPage051.rows) remaining 132 481 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage050.rows_length,
      Merge08Part0002DataPage051.rows_length, Nat.reduceAdd] using
      (show 132 + 481 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  33280).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 65 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 65 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 66)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage065.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage065.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage065.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 25732).take 481)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 33280).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  26213).take 289) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 51 + 101)).take 289 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 51 101 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 52)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage051.rows ++ remaining).drop 101).take 289) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage051.rows
    remaining 101 289 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage051.rows_length] using
      (show 101 + 289 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  33792).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 66 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 66 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 67)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage066.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage066.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage066.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 801
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 26213).take 289)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 33792).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 801) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  26502).take 360) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 51 + 390)).take 360 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 51 390 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 53)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage051.rows ++
      (Merge08Part0002DataPage052.rows ++ remaining)).drop 390).take 360) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage051.rows ++
    Merge08Part0002DataPage052.rows) remaining 390 360 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage051.rows_length,
      Merge08Part0002DataPage052.rows_length, Nat.reduceAdd] using
      (show 390 + 360 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  34304).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 67 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 67 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 68)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage067.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage067.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage067.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 872
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 26502).take 360)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 34304).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 872) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  26862).take 423) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 52 + 238)).take 423 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 52 238 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 54)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage052.rows ++
      (Merge08Part0002DataPage053.rows ++ remaining)).drop 238).take 423) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage052.rows ++
    Merge08Part0002DataPage053.rows) remaining 238 423 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage052.rows_length,
      Merge08Part0002DataPage053.rows_length, Nat.reduceAdd] using
      (show 238 + 423 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  34816).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 68 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 68 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 69)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage068.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage068.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage068.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 26862).take 423)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 34816).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  27285).take 277) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 53 + 149)).take 277 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 53 149 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 54)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage053.rows ++ remaining).drop 149).take 277) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage053.rows
    remaining 149 277 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage053.rows_length] using
      (show 149 + 277 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  35328).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 69 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 69 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 70)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage069.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage069.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage069.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 789
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 27285).take 277)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 35328).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 789) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069
end
