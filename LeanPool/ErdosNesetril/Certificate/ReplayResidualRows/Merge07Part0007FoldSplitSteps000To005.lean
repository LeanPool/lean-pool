/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0961
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice006
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps022To029

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject000To005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice000

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 0).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 0).take
    512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 0 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 0 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 1)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage000.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage000.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage000.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice000

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice001

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 512).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    512).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 1 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 1 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 2)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage001.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage001.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage001.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice001

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice002

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 1024).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    1024).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 2 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 2 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 3)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage002.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage002.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage002.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice002

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice003

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 1536).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    1536).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 3 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 3 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 4)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage003.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage003.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage003.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice003

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice004

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 2048).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    2048).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 4 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 4 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 5)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage004.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage004.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage004.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice004

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice005

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 2560).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    2560).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 5 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 5 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 6)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage005.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage005.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage005.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice005
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject014To021 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 548
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 706).take 36)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 7168).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 706).take
    36) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 1 + 194)).take 36 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 1 194 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 2)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage001.rows ++ remaining).drop 194).take 36) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage001.rows
      remaining 194 36 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage001.rows_length] using
        (show 194 + 36 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    7168).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 14 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 14 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 15)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage014.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage014.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage014.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 548) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 590
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 742).take 78)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 7680).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 742).take
    78) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 1 + 230)).take 78 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 1 230 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 2)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage001.rows ++ remaining).drop 230).take 78) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage001.rows
      remaining 230 78 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage001.rows_length] using
        (show 230 + 78 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    7680).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 15 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 15 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 16)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage015.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage015.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage015.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 590) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 874
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 820).take 362)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 8192).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 820).take
    362) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 1 + 308)).take 362 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 1 308 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 3)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage001.rows ++
        (Merge06Part0014DataPage002.rows ++ remaining)).drop 308).take 362) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage001.rows ++
      Merge06Part0014DataPage002.rows) remaining 308 362 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage001.rows_length,
        Merge06Part0014DataPage002.rows_length, Nat.reduceAdd] using
        (show 308 + 362 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    8192).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 16 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 16 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 17)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage016.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage016.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage016.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 874) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 921
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 1182).take 409)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 8704).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    1182).take 409) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 2 + 158)).take 409 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 2 158 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 4)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage002.rows ++
        (Merge06Part0014DataPage003.rows ++ remaining)).drop 158).take 409) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage002.rows ++
      Merge06Part0014DataPage003.rows) remaining 158 409 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage002.rows_length,
        Merge06Part0014DataPage003.rows_length, Nat.reduceAdd] using
        (show 158 + 409 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    8704).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 17 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 17 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 18)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage017.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage017.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage017.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 921) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 1591).take 428)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 9216).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    1591).take 428) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 3 + 55)).take 428 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 3 55 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 4)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage003.rows ++ remaining).drop 55).take 428) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage003.rows
      remaining 55 428 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage003.rows_length] using
        (show 55 + 428 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    9216).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 18 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 18 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 19)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage018.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage018.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage018.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 648
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 2019).take 136)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 9728).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    2019).take 136) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 3 + 483)).take 136 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 3 483 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 5)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage003.rows ++
        (Merge06Part0014DataPage004.rows ++ remaining)).drop 483).take 136) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage003.rows ++
      Merge06Part0014DataPage004.rows) remaining 483 136 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage003.rows_length,
        Merge06Part0014DataPage004.rows_length, Nat.reduceAdd] using
        (show 483 + 136 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    9728).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 19 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 19 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 20)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage019.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage019.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage019.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 648) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 826
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 2155).take 314)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 10240).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    2155).take 314) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 4 + 107)).take 314 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 4 107 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 5)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage004.rows ++ remaining).drop 107).take 314) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage004.rows
      remaining 107 314 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage004.rows_length] using
        (show 107 + 314 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    10240).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 20 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 20 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 21)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage020.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage020.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage020.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 826) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 885
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 2469).take 373)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 10752).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    2469).take 373) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 4 + 421)).take 373 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 4 421 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 6)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage004.rows ++
        (Merge06Part0014DataPage005.rows ++ remaining)).drop 421).take 373) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage004.rows ++
      Merge06Part0014DataPage005.rows) remaining 421 373 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage004.rows_length,
        Merge06Part0014DataPage005.rows_length, Nat.reduceAdd] using
        (show 421 + 373 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    10752).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 21 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 21 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 22)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage021.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage021.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage021.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 885) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject006To013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 3072).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    3072).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 6 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 6 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 7)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage006.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage006.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage006.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 3584).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    3584).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 7 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 7 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 8)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage007.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage007.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage007.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 4096).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    4096).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 8 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 8 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 9)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage008.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage008.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage008.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 4608).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    4608).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 9 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 9 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 10)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage009.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage009.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage009.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 5120).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    5120).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 10 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 10 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 11)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage010.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage010.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage010.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 620
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 0).take 108)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 5632).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 0).take
    108) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 0 + 0)).take 108 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 0 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 1)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage000.rows ++ remaining).drop 0).take 108) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage000.rows
      remaining 0 108 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage000.rows_length] using
        (show 0 + 108 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    5632).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 11 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 11 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 12)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage011.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage011.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage011.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 620) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 849
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 108).take 337)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 6144).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 108).take
    337) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 0 + 108)).take 337 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 0 108 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 1)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage000.rows ++ remaining).drop 108).take 337) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage000.rows
      remaining 108 337 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage000.rows_length] using
        (show 108 + 337 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    6144).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 12 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 12 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 13)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage012.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage012.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage012.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 849) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 773
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 445).take 261)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 6656).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 445).take
    261) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 0 + 445)).take 261 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 0 445 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 2)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage000.rows ++
        (Merge06Part0014DataPage001.rows ++ remaining)).drop 445).take 261) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage000.rows ++
      Merge06Part0014DataPage001.rows) remaining 445 261 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage000.rows_length,
        Merge06Part0014DataPage001.rows_length, Nat.reduceAdd] using
        (show 445 + 261 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    6656).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 13 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 13 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 14)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage013.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage013.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage013.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 773) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps000To005 -/
section
/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps014To021 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt021 :
    prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 21)
      (leftInput.drop 2469) (rightInput.drop 10752) = rows := by
  change prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((373, 512) :: schedule.drop 22) (leftInput.drop 2469) (rightInput.drop 10752) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021.rows rows
    2469 10752 373 512 2842 11264 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 20)
      (leftInput.drop 2155) (rightInput.drop 10240) = rows := by
  change prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((314, 512) :: schedule.drop 21) (leftInput.drop 2155) (rightInput.drop 10240) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020.rows rows
    2155 10240 314 512 2469 10752 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020.checked)
    foldAt021

theorem foldAt019 :
    prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 19)
      (leftInput.drop 2019) (rightInput.drop 9728) = rows := by
  change prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((136, 512) :: schedule.drop 20) (leftInput.drop 2019) (rightInput.drop 9728) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019.rows rows
    2019 9728 136 512 2155 10240 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019.checked)
    foldAt020

theorem foldAt018 :
    prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 18)
      (leftInput.drop 1591) (rightInput.drop 9216) = rows := by
  change prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((428, 512) :: schedule.drop 19) (leftInput.drop 1591) (rightInput.drop 9216) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018.rows rows
    1591 9216 428 512 2019 9728 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 17)
      (leftInput.drop 1182) (rightInput.drop 8704) = rows := by
  change prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((409, 512) :: schedule.drop 18) (leftInput.drop 1182) (rightInput.drop 8704) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017.rows rows
    1182 8704 409 512 1591 9216 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 16)
      (leftInput.drop 820) (rightInput.drop 8192) = rows := by
  change prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((362, 512) :: schedule.drop 17) (leftInput.drop 820) (rightInput.drop 8192) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016.rows rows
    820 8192 362 512 1182 8704 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 15)
      (leftInput.drop 742) (rightInput.drop 7680) = rows := by
  change prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((78, 512) :: schedule.drop 16) (leftInput.drop 742) (rightInput.drop 7680) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015.rows rows
    742 7680 78 512 820 8192 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 14)
      (leftInput.drop 706) (rightInput.drop 7168) = rows := by
  change prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((36, 512) :: schedule.drop 15) (leftInput.drop 706) (rightInput.drop 7168) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014.rows rows
    706 7168 36 512 742 7680 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014.checked)
    foldAt015

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps006To013 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt013 :
    prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 13)
      (leftInput.drop 445) (rightInput.drop 6656) = rows := by
  change prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((261, 512) :: schedule.drop 14) (leftInput.drop 445) (rightInput.drop 6656) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013.rows rows
    445 6656 261 512 706 7168 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 12)
      (leftInput.drop 108) (rightInput.drop 6144) = rows := by
  change prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((337, 512) :: schedule.drop 13) (leftInput.drop 108) (rightInput.drop 6144) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012.rows rows
    108 6144 337 512 445 6656 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012.checked)
    foldAt013

theorem foldAt011 :
    prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 11)
      (leftInput.drop 0) (rightInput.drop 5632) = rows := by
  change prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((108, 512) :: schedule.drop 12) (leftInput.drop 0) (rightInput.drop 5632) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011.rows rows
    0 5632 108 512 108 6144 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011.checked)
    foldAt012

theorem foldAt010 :
    prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 10)
      (leftInput.drop 0) (rightInput.drop 5120) = rows := by
  change prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 11) (leftInput.drop 0) (rightInput.drop 5120) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010.rows rows
    0 5120 0 512 0 5632 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 9)
      (leftInput.drop 0) (rightInput.drop 4608) = rows := by
  change prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 10) (leftInput.drop 0) (rightInput.drop 4608) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009.rows rows
    0 4608 0 512 0 5120 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 8)
      (leftInput.drop 0) (rightInput.drop 4096) = rows := by
  change prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 9) (leftInput.drop 0) (rightInput.drop 4096) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008.rows rows
    0 4096 0 512 0 4608 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 7)
      (leftInput.drop 0) (rightInput.drop 3584) = rows := by
  change prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 8) (leftInput.drop 0) (rightInput.drop 3584) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007.rows rows
    0 3584 0 512 0 4096 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 6)
      (leftInput.drop 0) (rightInput.drop 3072) = rows := by
  change prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 7) (leftInput.drop 0) (rightInput.drop 3072) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006.rows rows
    0 3072 0 512 0 3584 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006.checked)
    foldAt007

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps000To005 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt005 :
    prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 5)
      (leftInput.drop 0) (rightInput.drop 2560) = rows := by
  change prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 6) (leftInput.drop 0) (rightInput.drop 2560) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice005.rows rows
    0 2560 0 512 0 3072 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 4)
      (leftInput.drop 0) (rightInput.drop 2048) = rows := by
  change prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 5) (leftInput.drop 0) (rightInput.drop 2048) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice004.rows rows
    0 2048 0 512 0 2560 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice004.checked)
    foldAt005

theorem foldAt003 :
    prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 3)
      (leftInput.drop 0) (rightInput.drop 1536) = rows := by
  change prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 4) (leftInput.drop 0) (rightInput.drop 1536) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice003.rows rows
    0 1536 0 512 0 2048 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice003.checked)
    foldAt004

theorem foldAt002 :
    prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 2)
      (leftInput.drop 0) (rightInput.drop 1024) = rows := by
  change prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 3) (leftInput.drop 0) (rightInput.drop 1024) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice002.rows rows
    0 1024 0 512 0 1536 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 1)
      (leftInput.drop 0) (rightInput.drop 512) = rows := by
  change prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 2) (leftInput.drop 0) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice001.rows rows
    0 512 0 512 0 1024 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice000.rows rows
    0 0 0 512 0 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end
end
