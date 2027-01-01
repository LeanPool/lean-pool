/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject000To005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 0).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 0).take
    512) = rightDataWindow := by
    rw [Merge09Part0001DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
      Merge09Part0001DataTable.lastPage).drop (512 * 0 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
      Merge09Part0001DataTable.lastPage 0 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 1)
      Merge09Part0001DataTable.lastPage
    change (((Merge09Part0001DataPage000.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage000.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge09Part0001DataPage000.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice001

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  0).take 140) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 0 + 0)).take 140 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 0 0 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 1)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage000.rows ++ remaining).drop 0).take 140) = _
  refine (DataOnlyMerge.takeWithinPage DegreeWindow09Part0000DataPage000.rows
    remaining 0 140 ?_).trans ?_
  · simpa only [DegreeWindow09Part0000DataPage000.rows_length] using
      (show 0 + 140 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  512).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 1 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 1 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 2)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage001.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage001.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage001.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 652
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 0).take 140)
      ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 512).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 652) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice001

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice002

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  140).take 451) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 0 + 140)).take 451 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 0 140 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 2)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage000.rows ++
      (DegreeWindow09Part0000DataPage001.rows ++ remaining)).drop 140).take 451) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage000.rows ++
    DegreeWindow09Part0000DataPage001.rows) remaining 140 451 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage000.rows_length,
      DegreeWindow09Part0000DataPage001.rows_length, Nat.reduceAdd] using
      (show 140 + 451 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  1024).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 2 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 2 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 3)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage002.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage002.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage002.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 140).take 451)
      ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 1024).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice002

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice003

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  591).take 447) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 1 + 79)).take 447 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 1 79 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 3)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage001.rows ++
      (DegreeWindow09Part0000DataPage002.rows ++ remaining)).drop 79).take 447) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage001.rows ++
    DegreeWindow09Part0000DataPage002.rows) remaining 79 447 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage001.rows_length,
      DegreeWindow09Part0000DataPage002.rows_length, Nat.reduceAdd] using
      (show 79 + 447 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  1536).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 3 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 3 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 4)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage003.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage003.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage003.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 591).take 447)
      ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 1536).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice003

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice004

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  1038).take 506) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 2 + 14)).take 506 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 2 14 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 4)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage002.rows ++
      (DegreeWindow09Part0000DataPage003.rows ++ remaining)).drop 14).take 506) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage002.rows ++
    DegreeWindow09Part0000DataPage003.rows) remaining 14 506 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage002.rows_length,
      DegreeWindow09Part0000DataPage003.rows_length, Nat.reduceAdd] using
      (show 14 + 506 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  2048).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 4 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 4 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 5)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage004.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage004.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage004.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1018
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 1038).take
      506) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 2048).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1018) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice004

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice005

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  1544).take 497) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 3 + 8)).take 497 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 3 8 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 4)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage003.rows ++ remaining).drop 8).take 497) = _
  refine (DataOnlyMerge.takeWithinPage DegreeWindow09Part0000DataPage003.rows
    remaining 8 497 ?_).trans ?_
  · simpa only [DegreeWindow09Part0000DataPage003.rows_length] using
      (show 8 + 497 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  2560).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 5 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 5 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 6)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage005.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage005.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage005.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1009
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 1544).take
      497) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 2560).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1009) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice005
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject006To013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice006

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  2041).take 496) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 3 + 505)).take 496 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 3 505 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 5)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage003.rows ++
      (DegreeWindow09Part0000DataPage004.rows ++ remaining)).drop 505).take 496) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage003.rows ++
    DegreeWindow09Part0000DataPage004.rows) remaining 505 496 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage003.rows_length,
      DegreeWindow09Part0000DataPage004.rows_length, Nat.reduceAdd] using
      (show 505 + 496 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  3072).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 6 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 6 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 7)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage006.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage006.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage006.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1008
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 2041).take
      496) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 3072).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1008) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice006

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice007

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  2537).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 4 + 489)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 4 489 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 6)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage004.rows ++
      (DegreeWindow09Part0000DataPage005.rows ++ remaining)).drop 489).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage004.rows ++
    DegreeWindow09Part0000DataPage005.rows) remaining 489 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage004.rows_length,
      DegreeWindow09Part0000DataPage005.rows_length, Nat.reduceAdd] using
      (show 489 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  3584).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 7 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 7 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 8)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage007.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage007.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage007.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 2537).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 3584).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice007

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice008

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  3049).take 502) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 5 + 489)).take 502 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 5 489 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 7)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage005.rows ++
      (DegreeWindow09Part0000DataPage006.rows ++ remaining)).drop 489).take 502) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage005.rows ++
    DegreeWindow09Part0000DataPage006.rows) remaining 489 502 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage005.rows_length,
      DegreeWindow09Part0000DataPage006.rows_length, Nat.reduceAdd] using
      (show 489 + 502 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  4096).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 8 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 8 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 9)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage008.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage008.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage008.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1014
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 3049).take
      502) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 4096).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1014) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice008

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice009

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  3551).take 505) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 6 + 479)).take 505 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 6 479 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 8)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage006.rows ++
      (DegreeWindow09Part0000DataPage007.rows ++ remaining)).drop 479).take 505) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage006.rows ++
    DegreeWindow09Part0000DataPage007.rows) remaining 479 505 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage006.rows_length,
      DegreeWindow09Part0000DataPage007.rows_length, Nat.reduceAdd] using
      (show 479 + 505 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  4608).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 9 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 9 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 10)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage009.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage009.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage009.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 3551).take
      505) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 4608).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice009

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice010

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  4056).take 505) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 7 + 472)).take 505 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 7 472 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 9)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage007.rows ++
      (DegreeWindow09Part0000DataPage008.rows ++ remaining)).drop 472).take 505) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage007.rows ++
    DegreeWindow09Part0000DataPage008.rows) remaining 472 505 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage007.rows_length,
      DegreeWindow09Part0000DataPage008.rows_length, Nat.reduceAdd] using
      (show 472 + 505 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  5120).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 10 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 10 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 11)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage010.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage010.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage010.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 4056).take
      505) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 5120).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice010

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice011

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  4561).take 507) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 8 + 465)).take 507 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 8 465 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 10)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage008.rows ++
      (DegreeWindow09Part0000DataPage009.rows ++ remaining)).drop 465).take 507) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage008.rows ++
    DegreeWindow09Part0000DataPage009.rows) remaining 465 507 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage008.rows_length,
      DegreeWindow09Part0000DataPage009.rows_length, Nat.reduceAdd] using
      (show 465 + 507 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  5632).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 11 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 11 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 12)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage011.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage011.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage011.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1019
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 4561).take
      507) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 5632).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1019) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice011

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice012

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  5068).take 510) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 9 + 460)).take 510 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 9 460 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 11)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage009.rows ++
      (DegreeWindow09Part0000DataPage010.rows ++ remaining)).drop 460).take 510) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage009.rows ++
    DegreeWindow09Part0000DataPage010.rows) remaining 460 510 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage009.rows_length,
      DegreeWindow09Part0000DataPage010.rows_length, Nat.reduceAdd] using
      (show 460 + 510 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  6144).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 12 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 12 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 13)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage012.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage012.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage012.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 5068).take
      510) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 6144).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice012

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice013

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  5578).take 508) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 10 + 458)).take 508 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 10 458 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 12)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage010.rows ++
      (DegreeWindow09Part0000DataPage011.rows ++ remaining)).drop 458).take 508) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage010.rows ++
    DegreeWindow09Part0000DataPage011.rows) remaining 458 508 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage010.rows_length,
      DegreeWindow09Part0000DataPage011.rows_length, Nat.reduceAdd] using
      (show 458 + 508 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  6656).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 13 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 13 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 14)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage013.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage013.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage013.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 5578).take
      508) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 6656).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice013
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject014To021 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  6086).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 11 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 11 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 13)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage011.rows ++
      (DegreeWindow09Part0000DataPage012.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage011.rows ++
    DegreeWindow09Part0000DataPage012.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage011.rows_length,
      DegreeWindow09Part0000DataPage012.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  7168).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 14 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 14 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 15)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage014.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage014.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage014.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 6086).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 7168).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice015

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  6598).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 12 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 12 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 14)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage012.rows ++
      (DegreeWindow09Part0000DataPage013.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage012.rows ++
    DegreeWindow09Part0000DataPage013.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage012.rows_length,
      DegreeWindow09Part0000DataPage013.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  7680).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 15 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 15 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 16)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage015.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage015.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage015.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 6598).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 7680).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice015

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice016

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  7110).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 13 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 13 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 15)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage013.rows ++
      (DegreeWindow09Part0000DataPage014.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage013.rows ++
    DegreeWindow09Part0000DataPage014.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage013.rows_length,
      DegreeWindow09Part0000DataPage014.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  8192).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 16 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 16 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 17)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage016.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage016.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage016.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 7110).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 8192).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice016

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice017

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  7622).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 14 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 14 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 16)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage014.rows ++
      (DegreeWindow09Part0000DataPage015.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage014.rows ++
    DegreeWindow09Part0000DataPage015.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage014.rows_length,
      DegreeWindow09Part0000DataPage015.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  8704).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 17 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 17 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 18)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage017.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage017.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage017.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 7622).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 8704).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice017

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice018

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  8134).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 15 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 15 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 17)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage015.rows ++
      (DegreeWindow09Part0000DataPage016.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage015.rows ++
    DegreeWindow09Part0000DataPage016.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage015.rows_length,
      DegreeWindow09Part0000DataPage016.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  9216).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 18 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 18 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 19)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage018.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage018.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage018.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 8134).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 9216).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice018

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice019

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  8646).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 16 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 16 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 18)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage016.rows ++
      (DegreeWindow09Part0000DataPage017.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage016.rows ++
    DegreeWindow09Part0000DataPage017.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage016.rows_length,
      DegreeWindow09Part0000DataPage017.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  9728).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 19 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 19 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 20)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage019.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage019.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage019.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 8646).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 9728).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice019

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice020

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  9158).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 17 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 17 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 19)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage017.rows ++
      (DegreeWindow09Part0000DataPage018.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage017.rows ++
    DegreeWindow09Part0000DataPage018.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage017.rows_length,
      DegreeWindow09Part0000DataPage018.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  10240).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 20 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 20 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 21)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage020.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage020.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage020.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 9158).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 10240).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice020

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice021

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  9670).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 18 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 18 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 20)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage018.rows ++
      (DegreeWindow09Part0000DataPage019.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage018.rows ++
    DegreeWindow09Part0000DataPage019.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage018.rows_length,
      DegreeWindow09Part0000DataPage019.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  10752).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 21 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 21 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 22)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage021.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage021.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage021.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 9670).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 10752).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice021
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject022To029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice022

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  10182).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 19 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 19 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 21)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage019.rows ++
      (DegreeWindow09Part0000DataPage020.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage019.rows ++
    DegreeWindow09Part0000DataPage020.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage019.rows_length,
      DegreeWindow09Part0000DataPage020.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  11264).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 22 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 22 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 23)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage022.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage022.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage022.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 10182).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 11264).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice022

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice023

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  10694).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 20 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 20 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 22)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage020.rows ++
      (DegreeWindow09Part0000DataPage021.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage020.rows ++
    DegreeWindow09Part0000DataPage021.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage020.rows_length,
      DegreeWindow09Part0000DataPage021.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  11776).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 23 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 23 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 24)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage023.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage023.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage023.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 10694).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 11776).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice023

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice024

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  11206).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 21 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 21 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 23)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage021.rows ++
      (DegreeWindow09Part0000DataPage022.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage021.rows ++
    DegreeWindow09Part0000DataPage022.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage021.rows_length,
      DegreeWindow09Part0000DataPage022.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  12288).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 24 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 24 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 25)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage024.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage024.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage024.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 11206).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 12288).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice024

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice025

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  11718).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 22 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 22 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 24)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage022.rows ++
      (DegreeWindow09Part0000DataPage023.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage022.rows ++
    DegreeWindow09Part0000DataPage023.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage022.rows_length,
      DegreeWindow09Part0000DataPage023.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  12800).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 25 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 25 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 26)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage025.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage025.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage025.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 11718).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 12800).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice025

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  12230).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 23 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 23 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 25)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage023.rows ++
      (DegreeWindow09Part0000DataPage024.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage023.rows ++
    DegreeWindow09Part0000DataPage024.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage023.rows_length,
      DegreeWindow09Part0000DataPage024.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  13312).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 26 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 26 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 27)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage026.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage026.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage026.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 12230).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 13312).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice027

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  12742).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 24 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 24 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 26)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage024.rows ++
      (DegreeWindow09Part0000DataPage025.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage024.rows ++
    DegreeWindow09Part0000DataPage025.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage024.rows_length,
      DegreeWindow09Part0000DataPage025.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  13824).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 27 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 27 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 28)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage027.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage027.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage027.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 12742).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 13824).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice027

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice028

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  13254).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 25 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 25 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 27)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage025.rows ++
      (DegreeWindow09Part0000DataPage026.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage025.rows ++
    DegreeWindow09Part0000DataPage026.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage025.rows_length,
      DegreeWindow09Part0000DataPage026.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  14336).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 28 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 28 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 29)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage028.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage028.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage028.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 13254).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 14336).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice028

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice029

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  13766).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 26 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 26 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 28)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage026.rows ++
      (DegreeWindow09Part0000DataPage027.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage026.rows ++
    DegreeWindow09Part0000DataPage027.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage026.rows_length,
      DegreeWindow09Part0000DataPage027.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  14848).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 29 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 29 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 30)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage029.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage029.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage029.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 13766).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 14848).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice029
end
end
