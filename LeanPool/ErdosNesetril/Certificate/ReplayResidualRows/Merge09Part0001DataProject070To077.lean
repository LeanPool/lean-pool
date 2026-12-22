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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice071

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  27562).take 229) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 53 + 426)).take 229 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 53 426 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 55)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage053.rows ++
      (Merge08Part0002DataPage054.rows ++ remaining)).drop 426).take 229) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage053.rows ++
    Merge08Part0002DataPage054.rows) remaining 426 229 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage053.rows_length,
      Merge08Part0002DataPage054.rows_length, Nat.reduceAdd] using
      (show 426 + 229 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  35840).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 70 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 70 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 71)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage070.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage070.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage070.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 741
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 27562).take 229)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 35840).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 741) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  27791).take 359) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 54 + 143)).take 359 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 54 143 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 55)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage054.rows ++ remaining).drop 143).take 359) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage054.rows
    remaining 143 359 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage054.rows_length] using
      (show 143 + 359 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  36352).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 71 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 71 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 72)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage071.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage071.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage071.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 871
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 27791).take 359)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 36352).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 871) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  28150).take 374) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 54 + 502)).take 374 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 54 502 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 56)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage054.rows ++
      (Merge08Part0002DataPage055.rows ++ remaining)).drop 502).take 374) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage054.rows ++
    Merge08Part0002DataPage055.rows) remaining 502 374 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage054.rows_length,
      Merge08Part0002DataPage055.rows_length, Nat.reduceAdd] using
      (show 502 + 374 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  36864).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 72 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 72 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 73)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage072.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage072.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage072.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 886
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 28150).take 374)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 36864).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 886) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  28524).take 426) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 55 + 364)).take 426 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 55 364 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 57)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage055.rows ++
      (Merge08Part0002DataPage056.rows ++ remaining)).drop 364).take 426) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage055.rows ++
    Merge08Part0002DataPage056.rows) remaining 364 426 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage055.rows_length,
      Merge08Part0002DataPage056.rows_length, Nat.reduceAdd] using
      (show 364 + 426 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  37376).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 73 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 73 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 74)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage073.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage073.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage073.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 938
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 28524).take 426)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 37376).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 938) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  28950).take 467) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 56 + 278)).take 467 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 56 278 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 58)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage056.rows ++
      (Merge08Part0002DataPage057.rows ++ remaining)).drop 278).take 467) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage056.rows ++
    Merge08Part0002DataPage057.rows) remaining 278 467 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage056.rows_length,
      Merge08Part0002DataPage057.rows_length, Nat.reduceAdd] using
      (show 278 + 467 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  37888).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 74 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 74 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 75)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage074.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage074.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage074.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 28950).take 467)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 37888).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  29417).take 231) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 57 + 233)).take 231 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 57 233 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 58)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage057.rows ++ remaining).drop 233).take 231) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage057.rows
    remaining 233 231 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage057.rows_length] using
      (show 233 + 231 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  38400).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 75 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 75 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 76)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage075.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage075.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage075.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 743
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 29417).take 231)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 38400).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 743) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  29648).take 298) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 57 + 464)).take 298 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 57 464 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 59)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage057.rows ++
      (Merge08Part0002DataPage058.rows ++ remaining)).drop 464).take 298) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage057.rows ++
    Merge08Part0002DataPage058.rows) remaining 464 298 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage057.rows_length,
      Merge08Part0002DataPage058.rows_length, Nat.reduceAdd] using
      (show 464 + 298 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  38912).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 76 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 76 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 77)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage076.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage076.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage076.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 810
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 29648).take 298)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 38912).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 810) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  29946).take 395) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 58 + 250)).take 395 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 58 250 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 60)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage058.rows ++
      (Merge08Part0002DataPage059.rows ++ remaining)).drop 250).take 395) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage058.rows ++
    Merge08Part0002DataPage059.rows) remaining 250 395 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage058.rows_length,
      Merge08Part0002DataPage059.rows_length, Nat.reduceAdd] using
      (show 250 + 395 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  39424).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 77 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 77 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 78)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage077.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage077.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage077.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 907
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 29946).take 395)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 39424).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 907) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077
end
