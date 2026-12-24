/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0006DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0003Slice083

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice086

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 529
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 828).take 17)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 44032).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 828).take
    17) = leftDataWindow := by
    rw [Merge07Part0006DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage).drop (512 * 1 + 316)).take 17 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage 1 316 (by decide)]
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    44032).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 86 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 86 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 87)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage086.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage086.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage086.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 529) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice086

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice087

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 558
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 845).take 46)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 44544).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 845).take
    46) = leftDataWindow := by
    rw [Merge07Part0006DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage).drop (512 * 1 + 333)).take 46 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage 1 333 (by decide)]
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    44544).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 87 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 87 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 88)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage087.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage087.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage087.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 558) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice087

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice088

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 557
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 891).take 45)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 45056).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 891).take
    45) = leftDataWindow := by
    rw [Merge07Part0006DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage).drop (512 * 1 + 379)).take 45 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage 1 379 (by decide)]
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    45056).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 88 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 88 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 89)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage088.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage088.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage088.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 557) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice088

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice089

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 532
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 936).take 20)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 45568).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 936).take
    20) = leftDataWindow := by
    rw [Merge07Part0006DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage).drop (512 * 1 + 424)).take 20 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage 1 424 (by decide)]
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    45568).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 89 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 89 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 90)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage089.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage089.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage089.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 532) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice089

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice090

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 533
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 956).take 21)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 46080).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 956).take
    21) = leftDataWindow := by
    rw [Merge07Part0006DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage).drop (512 * 1 + 444)).take 21 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage 1 444 (by decide)]
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    46080).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 90 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 90 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 91)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage090.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage090.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage090.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 533) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice090

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice091

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 515
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 977).take 3)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 46592).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 977).take
    3) = leftDataWindow := by
    rw [Merge07Part0006DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage).drop (512 * 1 + 465)).take 3 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage 1 465 (by decide)]
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    46592).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 91 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 91 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 92)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage091.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage091.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage091.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 515) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice091

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice092

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 528
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 980).take 16)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 47104).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.drop 980).take
    16) = leftDataWindow := by
    rw [Merge07Part0006DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage).drop (512 * 1 + 468)).take 16 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0006DataTable.fullPages
      Merge07Part0006DataTable.lastPage 1 468 (by decide)]
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    47104).take 512) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 92 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 92 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge07Part0007DataTable.fullPages.drop 93)
      Merge07Part0007DataTable.lastPage
    change (((Merge07Part0007DataPage092.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge07Part0007DataPage092.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge07Part0007DataPage092.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 528) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice092

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice093

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 253
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop 47616).take 253) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.drop
    47616).take 253) = rightDataWindow := by
    rw [Merge07Part0007DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage).drop (512 * 93 + 0)).take 253 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge07Part0007DataTable.fullPages
      Merge07Part0007DataTable.lastPage 93 0 (by decide)]
    rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 253) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice093
end
