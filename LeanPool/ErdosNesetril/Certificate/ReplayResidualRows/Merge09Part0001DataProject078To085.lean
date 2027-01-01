/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice071

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  30341).take 381) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 59 + 133)).take 381 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 59 133 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 61)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage059.rows ++
      (Merge08Part0002DataPage060.rows ++ remaining)).drop 133).take 381) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage059.rows ++
    Merge08Part0002DataPage060.rows) remaining 133 381 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage059.rows_length,
      Merge08Part0002DataPage060.rows_length, Nat.reduceAdd] using
      (show 133 + 381 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  39936).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 78 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 78 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 79)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage078.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage078.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage078.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 30341).take 381)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 39936).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  30722).take 297) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 60 + 2)).take 297 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 60 2 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 61)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage060.rows ++ remaining).drop 2).take 297) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage060.rows
    remaining 2 297 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage060.rows_length] using
      (show 2 + 297 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  40448).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 79 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 79 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 80)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage079.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage079.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage079.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 809
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 30722).take 297)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 40448).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 809) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  31019).take 366) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 60 + 299)).take 366 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 60 299 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 62)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage060.rows ++
      (Merge08Part0002DataPage061.rows ++ remaining)).drop 299).take 366) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage060.rows ++
    Merge08Part0002DataPage061.rows) remaining 299 366 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage060.rows_length,
      Merge08Part0002DataPage061.rows_length, Nat.reduceAdd] using
      (show 299 + 366 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  40960).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 80 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 80 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 81)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage080.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage080.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage080.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 878
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 31019).take 366)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 40960).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 878) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  31385).take 340) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 61 + 153)).take 340 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 61 153 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 62)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage061.rows ++ remaining).drop 153).take 340) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage061.rows
    remaining 153 340 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage061.rows_length] using
      (show 153 + 340 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  41472).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 81 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 81 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 82)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage081.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage081.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage081.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 852
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 31385).take 340)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 41472).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 852) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  31725).take 416) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 61 + 493)).take 416 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 61 493 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 63)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage061.rows ++
      (Merge08Part0002DataPage062.rows ++ remaining)).drop 493).take 416) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage061.rows ++
    Merge08Part0002DataPage062.rows) remaining 493 416 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage061.rows_length,
      Merge08Part0002DataPage062.rows_length, Nat.reduceAdd] using
      (show 493 + 416 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  41984).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 82 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 82 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 83)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage082.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage082.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage082.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 928
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 31725).take 416)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 41984).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 928) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  32141).take 329) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 62 + 397)).take 329 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 62 397 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 64)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage062.rows ++
      (Merge08Part0002DataPage063.rows ++ remaining)).drop 397).take 329) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage062.rows ++
    Merge08Part0002DataPage063.rows) remaining 397 329 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage062.rows_length,
      Merge08Part0002DataPage063.rows_length, Nat.reduceAdd] using
      (show 397 + 329 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  42496).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 83 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 83 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 84)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage083.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage083.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage083.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 841
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 32141).take 329)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 42496).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 841) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  32470).take 282) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 63 + 214)).take 282 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 63 214 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 64)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage063.rows ++ remaining).drop 214).take 282) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage063.rows
    remaining 214 282 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage063.rows_length] using
      (show 214 + 282 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  43008).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 84 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 84 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 85)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage084.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage084.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage084.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 794
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 32470).take 282)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 43008).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 794) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  32752).take 315) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 63 + 496)).take 315 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 63 496 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 65)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage063.rows ++
      (Merge08Part0002DataPage064.rows ++ remaining)).drop 496).take 315) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage063.rows ++
    Merge08Part0002DataPage064.rows) remaining 496 315 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage063.rows_length,
      Merge08Part0002DataPage064.rows_length, Nat.reduceAdd] using
      (show 496 + 315 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  43520).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 85 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 85 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 86)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage085.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage085.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage085.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 827
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 32752).take 315)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 43520).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 827) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085
end
