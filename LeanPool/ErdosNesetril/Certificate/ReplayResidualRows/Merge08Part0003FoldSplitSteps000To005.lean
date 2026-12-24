/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0006DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice074
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0003Slice015
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003FoldSplitSteps022To029

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge08Part0003DataProject014To021 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 7168).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    7168).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 14 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 14 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 15)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage014.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage014.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage014.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice015

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 7680).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    7680).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 15 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 15 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 16)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage015.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage015.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage015.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice015

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice016

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 8192).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    8192).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 16 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 16 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 17)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage016.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage016.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage016.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice016

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice017

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 8704).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    8704).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 17 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 17 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 18)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage017.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage017.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage017.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice017

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice018

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 9216).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    9216).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 18 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 18 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 19)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage018.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage018.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage018.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice018

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice019

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 9728).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    9728).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 19 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 19 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 20)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage019.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage019.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage019.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice019

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice020

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 10240).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    10240).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 20 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 20 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 21)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage020.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage020.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage020.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice020

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice021

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 10752).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    10752).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 21 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 21 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 22)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage021.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage021.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage021.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice021
end
end

/- EN.Certificate.ReplayResidualRows.Merge08Part0003DataProject006To013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 3072).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    3072).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 6 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 6 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 7)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage006.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage006.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage006.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 3584).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    3584).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 7 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 7 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 8)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage007.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage007.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage007.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 4096).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    4096).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 8 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 8 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 9)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage008.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage008.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage008.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 4608).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    4608).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 9 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 9 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 10)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage009.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage009.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage009.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 5120).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    5120).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 10 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 10 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 11)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage010.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage010.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage010.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 5632).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    5632).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 11 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 11 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 12)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage011.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage011.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage011.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 6144).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    6144).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 12 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 12 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 13)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage012.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage012.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage012.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 6656).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    6656).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 13 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 13 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 14)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage013.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage013.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage013.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013
end
end

/- EN.Certificate.ReplayResidualRows.Merge08Part0003DataProject000To005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 0).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 0).take
    512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 0 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 0 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 1)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage000.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage000.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage000.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 512).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    512).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 1 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 1 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 2)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage001.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage001.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage001.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 1024).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    1024).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 2 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 2 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 3)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage002.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage002.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage002.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 1536).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    1536).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 3 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 3 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 4)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage003.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage003.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage003.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 2048).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    2048).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 4 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 4 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 5)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage004.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage004.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage004.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 2560).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    2560).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 5 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 5 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 6)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage005.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage005.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage005.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005
end
end

/- EN.Certificate.ReplayResidualRows.Merge08Part0003FoldSplitSteps000To005 -/
section
/- EN.Certificate.ReplayResidualRows.Merge08Part0003FoldSplitSteps014To021 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit


theorem foldAt021 :
    prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 21)
      (leftInput.drop 0) (rightInput.drop 10752) = rows := by
  change prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 22) (leftInput.drop 0) (rightInput.drop 10752) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice021.rows rows
    0 10752 0 512 0 11264 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 20)
      (leftInput.drop 0) (rightInput.drop 10240) = rows := by
  change prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 21) (leftInput.drop 0) (rightInput.drop 10240) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice020.rows rows
    0 10240 0 512 0 10752 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice020.checked)
    foldAt021

theorem foldAt019 :
    prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 19)
      (leftInput.drop 0) (rightInput.drop 9728) = rows := by
  change prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 20) (leftInput.drop 0) (rightInput.drop 9728) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice019.rows rows
    0 9728 0 512 0 10240 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice019.checked)
    foldAt020

theorem foldAt018 :
    prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 18)
      (leftInput.drop 0) (rightInput.drop 9216) = rows := by
  change prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 19) (leftInput.drop 0) (rightInput.drop 9216) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice018.rows rows
    0 9216 0 512 0 9728 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 17)
      (leftInput.drop 0) (rightInput.drop 8704) = rows := by
  change prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 18) (leftInput.drop 0) (rightInput.drop 8704) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice017.rows rows
    0 8704 0 512 0 9216 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 16)
      (leftInput.drop 0) (rightInput.drop 8192) = rows := by
  change prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 17) (leftInput.drop 0) (rightInput.drop 8192) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice016.rows rows
    0 8192 0 512 0 8704 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 15)
      (leftInput.drop 0) (rightInput.drop 7680) = rows := by
  change prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 16) (leftInput.drop 0) (rightInput.drop 7680) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice015.rows rows
    0 7680 0 512 0 8192 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 14)
      (leftInput.drop 0) (rightInput.drop 7168) = rows := by
  change prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 15) (leftInput.drop 0) (rightInput.drop 7168) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014.rows rows
    0 7168 0 512 0 7680 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014.checked)
    foldAt015

end EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge08Part0003FoldSplitSteps006To013 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit


theorem foldAt013 :
    prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 13)
      (leftInput.drop 0) (rightInput.drop 6656) = rows := by
  change prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 14) (leftInput.drop 0) (rightInput.drop 6656) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013.rows rows
    0 6656 0 512 0 7168 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 12)
      (leftInput.drop 0) (rightInput.drop 6144) = rows := by
  change prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 13) (leftInput.drop 0) (rightInput.drop 6144) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012.rows rows
    0 6144 0 512 0 6656 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012.checked)
    foldAt013

theorem foldAt011 :
    prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 11)
      (leftInput.drop 0) (rightInput.drop 5632) = rows := by
  change prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 12) (leftInput.drop 0) (rightInput.drop 5632) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011.rows rows
    0 5632 0 512 0 6144 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011.checked)
    foldAt012

theorem foldAt010 :
    prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 10)
      (leftInput.drop 0) (rightInput.drop 5120) = rows := by
  change prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 11) (leftInput.drop 0) (rightInput.drop 5120) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010.rows rows
    0 5120 0 512 0 5632 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 9)
      (leftInput.drop 0) (rightInput.drop 4608) = rows := by
  change prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 10) (leftInput.drop 0) (rightInput.drop 4608) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009.rows rows
    0 4608 0 512 0 5120 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 8)
      (leftInput.drop 0) (rightInput.drop 4096) = rows := by
  change prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 9) (leftInput.drop 0) (rightInput.drop 4096) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008.rows rows
    0 4096 0 512 0 4608 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 7)
      (leftInput.drop 0) (rightInput.drop 3584) = rows := by
  change prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 8) (leftInput.drop 0) (rightInput.drop 3584) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007.rows rows
    0 3584 0 512 0 4096 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 6)
      (leftInput.drop 0) (rightInput.drop 3072) = rows := by
  change prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 7) (leftInput.drop 0) (rightInput.drop 3072) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006.rows rows
    0 3072 0 512 0 3584 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006.checked)
    foldAt007

end EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge08Part0003FoldSplitSteps000To005 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit


theorem foldAt005 :
    prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 5)
      (leftInput.drop 0) (rightInput.drop 2560) = rows := by
  change prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 6) (leftInput.drop 0) (rightInput.drop 2560) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005.rows rows
    0 2560 0 512 0 3072 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 4)
      (leftInput.drop 0) (rightInput.drop 2048) = rows := by
  change prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 5) (leftInput.drop 0) (rightInput.drop 2048) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004.rows rows
    0 2048 0 512 0 2560 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004.checked)
    foldAt005

theorem foldAt003 :
    prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 3)
      (leftInput.drop 0) (rightInput.drop 1536) = rows := by
  change prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 4) (leftInput.drop 0) (rightInput.drop 1536) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003.rows rows
    0 1536 0 512 0 2048 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003.checked)
    foldAt004

theorem foldAt002 :
    prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 2)
      (leftInput.drop 0) (rightInput.drop 1024) = rows := by
  change prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 3) (leftInput.drop 0) (rightInput.drop 1024) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002.rows rows
    0 1024 0 512 0 1536 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 1)
      (leftInput.drop 0) (rightInput.drop 512) = rows := by
  change prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 2) (leftInput.drop 0) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001.rows rows
    0 512 0 512 0 1024 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000.rows rows
    0 0 0 512 0 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit
end
end
end
