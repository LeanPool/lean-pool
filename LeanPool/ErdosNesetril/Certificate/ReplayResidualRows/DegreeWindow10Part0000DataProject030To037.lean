/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice038
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice050
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice061

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject030To037 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice030

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  14278).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 27 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 27 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 29)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage027.rows ++
      (DegreeWindow09Part0000DataPage028.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage027.rows ++
    DegreeWindow09Part0000DataPage028.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage027.rows_length,
      DegreeWindow09Part0000DataPage028.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  15360).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 30 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 30 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 31)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage030.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage030.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage030.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 14278).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 15360).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice030

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice031

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  14790).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 28 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 28 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 30)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage028.rows ++
      (DegreeWindow09Part0000DataPage029.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage028.rows ++
    DegreeWindow09Part0000DataPage029.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage028.rows_length,
      DegreeWindow09Part0000DataPage029.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  15872).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 31 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 31 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 32)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage031.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage031.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage031.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 14790).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 15872).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice031

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice032

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  15302).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 29 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 29 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 31)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage029.rows ++
      (DegreeWindow09Part0000DataPage030.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage029.rows ++
    DegreeWindow09Part0000DataPage030.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage029.rows_length,
      DegreeWindow09Part0000DataPage030.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  16384).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 32 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 32 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 33)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage032.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage032.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage032.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 15302).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 16384).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice032

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice033

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  15814).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 30 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 30 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 32)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage030.rows ++
      (DegreeWindow09Part0000DataPage031.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage030.rows ++
    DegreeWindow09Part0000DataPage031.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage030.rows_length,
      DegreeWindow09Part0000DataPage031.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  16896).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 33 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 33 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 34)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage033.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage033.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage033.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 15814).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 16896).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice033

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice034

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  16326).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 31 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 31 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 33)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage031.rows ++
      (DegreeWindow09Part0000DataPage032.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage031.rows ++
    DegreeWindow09Part0000DataPage032.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage031.rows_length,
      DegreeWindow09Part0000DataPage032.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  17408).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 34 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 34 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 35)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage034.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage034.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage034.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 16326).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 17408).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice034

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice035

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  16838).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 32 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 32 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 34)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage032.rows ++
      (DegreeWindow09Part0000DataPage033.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage032.rows ++
    DegreeWindow09Part0000DataPage033.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage032.rows_length,
      DegreeWindow09Part0000DataPage033.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  17920).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 35 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 35 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 36)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage035.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage035.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage035.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 16838).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 17920).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice035

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice036

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  17350).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 33 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 33 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 35)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage033.rows ++
      (DegreeWindow09Part0000DataPage034.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage033.rows ++
    DegreeWindow09Part0000DataPage034.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage033.rows_length,
      DegreeWindow09Part0000DataPage034.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  18432).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 36 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 36 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 37)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage036.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage036.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage036.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 17350).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 18432).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice036

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice037

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  17862).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 34 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 34 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 36)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage034.rows ++
      (DegreeWindow09Part0000DataPage035.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage034.rows ++
    DegreeWindow09Part0000DataPage035.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage034.rows_length,
      DegreeWindow09Part0000DataPage035.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  18944).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 37 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 37 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 38)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage037.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage037.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage037.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 17862).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 18944).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice037
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject038To045 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice038

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  18374).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 35 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 35 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 37)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage035.rows ++
      (DegreeWindow09Part0000DataPage036.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage035.rows ++
    DegreeWindow09Part0000DataPage036.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage035.rows_length,
      DegreeWindow09Part0000DataPage036.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  19456).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 38 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 38 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 39)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage038.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage038.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage038.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 18374).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 19456).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice038

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice039

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  18886).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 36 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 36 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 38)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage036.rows ++
      (DegreeWindow09Part0000DataPage037.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage036.rows ++
    DegreeWindow09Part0000DataPage037.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage036.rows_length,
      DegreeWindow09Part0000DataPage037.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  19968).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 39 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 39 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 40)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage039.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage039.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage039.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 18886).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 19968).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice039

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice040

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  19398).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 37 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 37 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 39)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage037.rows ++
      (DegreeWindow09Part0000DataPage038.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage037.rows ++
    DegreeWindow09Part0000DataPage038.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage037.rows_length,
      DegreeWindow09Part0000DataPage038.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  20480).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 40 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 40 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 41)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage040.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage040.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage040.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 19398).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 20480).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice040

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice041

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  19910).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 38 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 38 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 40)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage038.rows ++
      (DegreeWindow09Part0000DataPage039.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage038.rows ++
    DegreeWindow09Part0000DataPage039.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage038.rows_length,
      DegreeWindow09Part0000DataPage039.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  20992).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 41 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 41 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 42)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage041.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage041.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage041.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 19910).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 20992).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice041

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice042

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  20422).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 39 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 39 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 41)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage039.rows ++
      (DegreeWindow09Part0000DataPage040.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage039.rows ++
    DegreeWindow09Part0000DataPage040.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage039.rows_length,
      DegreeWindow09Part0000DataPage040.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  21504).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 42 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 42 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 43)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage042.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage042.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage042.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 20422).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 21504).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice042

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice043

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  20934).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 40 + 454)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 40 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 42)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage040.rows ++
      (DegreeWindow09Part0000DataPage041.rows ++ remaining)).drop 454).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage040.rows ++
    DegreeWindow09Part0000DataPage041.rows) remaining 454 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage040.rows_length,
      DegreeWindow09Part0000DataPage041.rows_length, Nat.reduceAdd] using
      (show 454 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  22016).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 43 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 43 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 44)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage043.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage043.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage043.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 20934).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 22016).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice043

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice044

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  21446).take 511) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 41 + 454)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 41 454 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 43)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage041.rows ++
      (DegreeWindow09Part0000DataPage042.rows ++ remaining)).drop 454).take 511) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage041.rows ++
    DegreeWindow09Part0000DataPage042.rows) remaining 454 511 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage041.rows_length,
      DegreeWindow09Part0000DataPage042.rows_length, Nat.reduceAdd] using
      (show 454 + 511 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  22528).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 44 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 44 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 45)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage044.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage044.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage044.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 21446).take
      511) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 22528).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice044

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice045

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  21957).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 42 + 453)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 42 453 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 44)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage042.rows ++
      (DegreeWindow09Part0000DataPage043.rows ++ remaining)).drop 453).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage042.rows ++
    DegreeWindow09Part0000DataPage043.rows) remaining 453 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage042.rows_length,
      DegreeWindow09Part0000DataPage043.rows_length, Nat.reduceAdd] using
      (show 453 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  23040).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 45 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 45 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 46)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage045.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage045.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage045.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 21957).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 23040).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice045
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject046To053 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice046

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  22469).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 43 + 453)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 43 453 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 45)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage043.rows ++
      (DegreeWindow09Part0000DataPage044.rows ++ remaining)).drop 453).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage043.rows ++
    DegreeWindow09Part0000DataPage044.rows) remaining 453 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage043.rows_length,
      DegreeWindow09Part0000DataPage044.rows_length, Nat.reduceAdd] using
      (show 453 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  23552).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 46 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 46 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 47)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage046.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage046.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage046.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 22469).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 23552).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice046

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice047

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  22981).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 44 + 453)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 44 453 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 46)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage044.rows ++
      (DegreeWindow09Part0000DataPage045.rows ++ remaining)).drop 453).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage044.rows ++
    DegreeWindow09Part0000DataPage045.rows) remaining 453 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage044.rows_length,
      DegreeWindow09Part0000DataPage045.rows_length, Nat.reduceAdd] using
      (show 453 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  24064).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 47 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 47 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 48)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage047.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage047.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage047.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 22981).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 24064).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice047

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice048

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  23493).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 45 + 453)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 45 453 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 47)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage045.rows ++
      (DegreeWindow09Part0000DataPage046.rows ++ remaining)).drop 453).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage045.rows ++
    DegreeWindow09Part0000DataPage046.rows) remaining 453 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage045.rows_length,
      DegreeWindow09Part0000DataPage046.rows_length, Nat.reduceAdd] using
      (show 453 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  24576).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 48 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 48 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 49)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage048.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage048.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage048.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 23493).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 24576).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice048

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice049

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  24005).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 46 + 453)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 46 453 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 48)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage046.rows ++
      (DegreeWindow09Part0000DataPage047.rows ++ remaining)).drop 453).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage046.rows ++
    DegreeWindow09Part0000DataPage047.rows) remaining 453 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage046.rows_length,
      DegreeWindow09Part0000DataPage047.rows_length, Nat.reduceAdd] using
      (show 453 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  25088).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 49 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 49 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 50)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage049.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage049.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage049.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 24005).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 25088).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice049

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice050

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  24517).take 511) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 47 + 453)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 47 453 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 49)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage047.rows ++
      (DegreeWindow09Part0000DataPage048.rows ++ remaining)).drop 453).take 511) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage047.rows ++
    DegreeWindow09Part0000DataPage048.rows) remaining 453 511 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage047.rows_length,
      DegreeWindow09Part0000DataPage048.rows_length, Nat.reduceAdd] using
      (show 453 + 511 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  25600).take 511) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 50 + 0)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 50 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 51)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage050.rows ++ remaining).drop 0).take 511) = _
  refine (DataOnlyMerge.takeWithinPage Merge09Part0001DataPage050.rows
    remaining 0 511 ?_).trans ?_
  · simpa only [Merge09Part0001DataPage050.rows_length] using
      (show 0 + 511 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 24517).take
      511) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 25600).take
      511) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice050

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice051

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  25028).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 48 + 452)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 48 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 50)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage048.rows ++
      (DegreeWindow09Part0000DataPage049.rows ++ remaining)).drop 452).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage048.rows ++
    DegreeWindow09Part0000DataPage049.rows) remaining 452 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage048.rows_length,
      DegreeWindow09Part0000DataPage049.rows_length, Nat.reduceAdd] using
      (show 452 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  26111).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 50 + 511)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 50 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 52)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage050.rows ++
      (Merge09Part0001DataPage051.rows ++ remaining)).drop 511).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage050.rows ++
    Merge09Part0001DataPage051.rows) remaining 511 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage050.rows_length,
      Merge09Part0001DataPage051.rows_length, Nat.reduceAdd] using
      (show 511 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 25028).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 26111).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice051

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice052

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  25540).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 49 + 452)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 49 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 51)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage049.rows ++
      (DegreeWindow09Part0000DataPage050.rows ++ remaining)).drop 452).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage049.rows ++
    DegreeWindow09Part0000DataPage050.rows) remaining 452 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage049.rows_length,
      DegreeWindow09Part0000DataPage050.rows_length, Nat.reduceAdd] using
      (show 452 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  26623).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 51 + 511)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 51 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 53)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage051.rows ++
      (Merge09Part0001DataPage052.rows ++ remaining)).drop 511).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage051.rows ++
    Merge09Part0001DataPage052.rows) remaining 511 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage051.rows_length,
      Merge09Part0001DataPage052.rows_length, Nat.reduceAdd] using
      (show 511 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 25540).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 26623).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice052

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice053

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  26052).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 50 + 452)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 50 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 52)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage050.rows ++
      (DegreeWindow09Part0000DataPage051.rows ++ remaining)).drop 452).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage050.rows ++
    DegreeWindow09Part0000DataPage051.rows) remaining 452 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage050.rows_length,
      DegreeWindow09Part0000DataPage051.rows_length, Nat.reduceAdd] using
      (show 452 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  27135).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 52 + 511)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 52 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 54)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage052.rows ++
      (Merge09Part0001DataPage053.rows ++ remaining)).drop 511).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage052.rows ++
    Merge09Part0001DataPage053.rows) remaining 511 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage052.rows_length,
      Merge09Part0001DataPage053.rows_length, Nat.reduceAdd] using
      (show 511 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 26052).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 27135).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice053
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject054To061 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice054

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  26564).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 51 + 452)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 51 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 53)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage051.rows ++
      (DegreeWindow09Part0000DataPage052.rows ++ remaining)).drop 452).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage051.rows ++
    DegreeWindow09Part0000DataPage052.rows) remaining 452 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage051.rows_length,
      DegreeWindow09Part0000DataPage052.rows_length, Nat.reduceAdd] using
      (show 452 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  27647).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 53 + 511)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 53 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 55)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage053.rows ++
      (Merge09Part0001DataPage054.rows ++ remaining)).drop 511).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage053.rows ++
    Merge09Part0001DataPage054.rows) remaining 511 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage053.rows_length,
      Merge09Part0001DataPage054.rows_length, Nat.reduceAdd] using
      (show 511 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 26564).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 27647).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice054

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice055

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  27076).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 52 + 452)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 52 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 54)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage052.rows ++
      (DegreeWindow09Part0000DataPage053.rows ++ remaining)).drop 452).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage052.rows ++
    DegreeWindow09Part0000DataPage053.rows) remaining 452 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage052.rows_length,
      DegreeWindow09Part0000DataPage053.rows_length, Nat.reduceAdd] using
      (show 452 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  28159).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 54 + 511)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 54 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 56)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage054.rows ++
      (Merge09Part0001DataPage055.rows ++ remaining)).drop 511).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage054.rows ++
    Merge09Part0001DataPage055.rows) remaining 511 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage054.rows_length,
      Merge09Part0001DataPage055.rows_length, Nat.reduceAdd] using
      (show 511 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 27076).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 28159).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice055

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice056

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  27588).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 53 + 452)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 53 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 55)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage053.rows ++
      (DegreeWindow09Part0000DataPage054.rows ++ remaining)).drop 452).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage053.rows ++
    DegreeWindow09Part0000DataPage054.rows) remaining 452 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage053.rows_length,
      DegreeWindow09Part0000DataPage054.rows_length, Nat.reduceAdd] using
      (show 452 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  28671).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 55 + 511)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 55 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 57)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage055.rows ++
      (Merge09Part0001DataPage056.rows ++ remaining)).drop 511).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage055.rows ++
    Merge09Part0001DataPage056.rows) remaining 511 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage055.rows_length,
      Merge09Part0001DataPage056.rows_length, Nat.reduceAdd] using
      (show 511 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 27588).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 28671).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice056

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice057

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  28100).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 54 + 452)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 54 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 56)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage054.rows ++
      (DegreeWindow09Part0000DataPage055.rows ++ remaining)).drop 452).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage054.rows ++
    DegreeWindow09Part0000DataPage055.rows) remaining 452 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage054.rows_length,
      DegreeWindow09Part0000DataPage055.rows_length, Nat.reduceAdd] using
      (show 452 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  29183).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 56 + 511)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 56 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 58)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage056.rows ++
      (Merge09Part0001DataPage057.rows ++ remaining)).drop 511).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage056.rows ++
    Merge09Part0001DataPage057.rows) remaining 511 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage056.rows_length,
      Merge09Part0001DataPage057.rows_length, Nat.reduceAdd] using
      (show 511 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 28100).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 29183).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice057

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice058

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  28612).take 511) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 55 + 452)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 55 452 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 57)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage055.rows ++
      (DegreeWindow09Part0000DataPage056.rows ++ remaining)).drop 452).take 511) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage055.rows ++
    DegreeWindow09Part0000DataPage056.rows) remaining 452 511 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage055.rows_length,
      DegreeWindow09Part0000DataPage056.rows_length, Nat.reduceAdd] using
      (show 452 + 511 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  29695).take 511) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 57 + 511)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 57 511 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 59)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage057.rows ++
      (Merge09Part0001DataPage058.rows ++ remaining)).drop 511).take 511) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage057.rows ++
    Merge09Part0001DataPage058.rows) remaining 511 511 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage057.rows_length,
      Merge09Part0001DataPage058.rows_length, Nat.reduceAdd] using
      (show 511 + 511 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 28612).take
      511) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 29695).take
      511) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice058

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice059

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  29123).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 56 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 56 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 58)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage056.rows ++
      (DegreeWindow09Part0000DataPage057.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage056.rows ++
    DegreeWindow09Part0000DataPage057.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage056.rows_length,
      DegreeWindow09Part0000DataPage057.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  30206).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 58 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 58 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 60)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage058.rows ++
      (Merge09Part0001DataPage059.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage058.rows ++
    Merge09Part0001DataPage059.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage058.rows_length,
      Merge09Part0001DataPage059.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 29123).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 30206).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice059

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice060

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  29635).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 57 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 57 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 59)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage057.rows ++
      (DegreeWindow09Part0000DataPage058.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage057.rows ++
    DegreeWindow09Part0000DataPage058.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage057.rows_length,
      DegreeWindow09Part0000DataPage058.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  30718).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 59 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 59 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 61)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage059.rows ++
      (Merge09Part0001DataPage060.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage059.rows ++
    Merge09Part0001DataPage060.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage059.rows_length,
      Merge09Part0001DataPage060.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 29635).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 30718).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice060

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice061

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  30147).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 58 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 58 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 60)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage058.rows ++
      (DegreeWindow09Part0000DataPage059.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage058.rows ++
    DegreeWindow09Part0000DataPage059.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage058.rows_length,
      DegreeWindow09Part0000DataPage059.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  31230).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 60 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 60 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 62)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage060.rows ++
      (Merge09Part0001DataPage061.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage060.rows ++
    Merge09Part0001DataPage061.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage060.rows_length,
      Merge09Part0001DataPage061.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 30147).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 31230).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice061
end
end
