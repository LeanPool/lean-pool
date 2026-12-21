/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice061
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice072
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice087

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject062To069 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice062

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  30659).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 59 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 59 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 61)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage059.rows ++
      (DegreeWindow09Part0000DataPage060.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage059.rows ++
    DegreeWindow09Part0000DataPage060.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage059.rows_length,
      DegreeWindow09Part0000DataPage060.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  31742).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 61 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 61 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 63)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage061.rows ++
      (Merge09Part0001DataPage062.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage061.rows ++
    Merge09Part0001DataPage062.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage061.rows_length,
      Merge09Part0001DataPage062.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 30659).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 31742).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice062

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice063

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  31171).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 60 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 60 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 62)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage060.rows ++
      (DegreeWindow09Part0000DataPage061.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage060.rows ++
    DegreeWindow09Part0000DataPage061.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage060.rows_length,
      DegreeWindow09Part0000DataPage061.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  32254).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 62 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 62 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 64)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage062.rows ++
      (Merge09Part0001DataPage063.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage062.rows ++
    Merge09Part0001DataPage063.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage062.rows_length,
      Merge09Part0001DataPage063.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 31171).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 32254).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice063

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice064

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  31683).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 61 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 61 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 63)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage061.rows ++
      (DegreeWindow09Part0000DataPage062.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage061.rows ++
    DegreeWindow09Part0000DataPage062.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage061.rows_length,
      DegreeWindow09Part0000DataPage062.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  32766).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 63 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 63 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 65)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage063.rows ++
      (Merge09Part0001DataPage064.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage063.rows ++
    Merge09Part0001DataPage064.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage063.rows_length,
      Merge09Part0001DataPage064.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 31683).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 32766).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice064

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice065

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  32195).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 62 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 62 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 64)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage062.rows ++
      (DegreeWindow09Part0000DataPage063.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage062.rows ++
    DegreeWindow09Part0000DataPage063.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage062.rows_length,
      DegreeWindow09Part0000DataPage063.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  33278).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 64 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 64 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 66)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage064.rows ++
      (Merge09Part0001DataPage065.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage064.rows ++
    Merge09Part0001DataPage065.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage064.rows_length,
      Merge09Part0001DataPage065.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 32195).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 33278).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice065

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice066

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  32707).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 63 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 63 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 65)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage063.rows ++
      (DegreeWindow09Part0000DataPage064.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage063.rows ++
    DegreeWindow09Part0000DataPage064.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage063.rows_length,
      DegreeWindow09Part0000DataPage064.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  33790).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 65 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 65 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 67)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage065.rows ++
      (Merge09Part0001DataPage066.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage065.rows ++
    Merge09Part0001DataPage066.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage065.rows_length,
      Merge09Part0001DataPage066.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 32707).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 33790).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice066

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice067

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  33219).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 64 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 64 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 66)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage064.rows ++
      (DegreeWindow09Part0000DataPage065.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage064.rows ++
    DegreeWindow09Part0000DataPage065.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage064.rows_length,
      DegreeWindow09Part0000DataPage065.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  34302).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 66 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 66 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 68)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage066.rows ++
      (Merge09Part0001DataPage067.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage066.rows ++
    Merge09Part0001DataPage067.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage066.rows_length,
      Merge09Part0001DataPage067.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 33219).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 34302).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice067

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice068

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  33731).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 65 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 65 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 67)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage065.rows ++
      (DegreeWindow09Part0000DataPage066.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage065.rows ++
    DegreeWindow09Part0000DataPage066.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage065.rows_length,
      DegreeWindow09Part0000DataPage066.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  34814).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 67 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 67 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 69)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage067.rows ++
      (Merge09Part0001DataPage068.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage067.rows ++
    Merge09Part0001DataPage068.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage067.rows_length,
      Merge09Part0001DataPage068.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 33731).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 34814).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice068

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice069

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  34243).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 66 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 66 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 68)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage066.rows ++
      (DegreeWindow09Part0000DataPage067.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage066.rows ++
    DegreeWindow09Part0000DataPage067.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage066.rows_length,
      DegreeWindow09Part0000DataPage067.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  35326).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 68 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 68 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 70)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage068.rows ++
      (Merge09Part0001DataPage069.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage068.rows ++
    Merge09Part0001DataPage069.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage068.rows_length,
      Merge09Part0001DataPage069.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 34243).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 35326).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice069
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject070To077 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice070

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  34755).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 67 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 67 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 69)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage067.rows ++
      (DegreeWindow09Part0000DataPage068.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage067.rows ++
    DegreeWindow09Part0000DataPage068.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage067.rows_length,
      DegreeWindow09Part0000DataPage068.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  35838).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 69 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 69 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 71)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage069.rows ++
      (Merge09Part0001DataPage070.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage069.rows ++
    Merge09Part0001DataPage070.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage069.rows_length,
      Merge09Part0001DataPage070.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 34755).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 35838).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice070

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice071

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  35267).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 68 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 68 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 70)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage068.rows ++
      (DegreeWindow09Part0000DataPage069.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage068.rows ++
    DegreeWindow09Part0000DataPage069.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage068.rows_length,
      DegreeWindow09Part0000DataPage069.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  36350).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 70 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 70 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 72)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage070.rows ++
      (Merge09Part0001DataPage071.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage070.rows ++
    Merge09Part0001DataPage071.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage070.rows_length,
      Merge09Part0001DataPage071.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 35267).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 36350).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice071

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice072

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  35779).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 69 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 69 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 71)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage069.rows ++
      (DegreeWindow09Part0000DataPage070.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage069.rows ++
    DegreeWindow09Part0000DataPage070.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage069.rows_length,
      DegreeWindow09Part0000DataPage070.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  36862).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 71 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 71 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 73)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage071.rows ++
      (Merge09Part0001DataPage072.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage071.rows ++
    Merge09Part0001DataPage072.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage071.rows_length,
      Merge09Part0001DataPage072.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 35779).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 36862).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice072

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice073

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  36291).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 70 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 70 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 72)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage070.rows ++
      (DegreeWindow09Part0000DataPage071.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage070.rows ++
    DegreeWindow09Part0000DataPage071.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage070.rows_length,
      DegreeWindow09Part0000DataPage071.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  37374).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 72 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 72 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 74)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage072.rows ++
      (Merge09Part0001DataPage073.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage072.rows ++
    Merge09Part0001DataPage073.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage072.rows_length,
      Merge09Part0001DataPage073.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 36291).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 37374).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice073

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice074

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  36803).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 71 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 71 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 73)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage071.rows ++
      (DegreeWindow09Part0000DataPage072.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage071.rows ++
    DegreeWindow09Part0000DataPage072.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage071.rows_length,
      DegreeWindow09Part0000DataPage072.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  37886).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 73 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 73 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 75)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage073.rows ++
      (Merge09Part0001DataPage074.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage073.rows ++
    Merge09Part0001DataPage074.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage073.rows_length,
      Merge09Part0001DataPage074.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 36803).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 37886).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice074

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice075

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  37315).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 72 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 72 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 74)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage072.rows ++
      (DegreeWindow09Part0000DataPage073.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage072.rows ++
    DegreeWindow09Part0000DataPage073.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage072.rows_length,
      DegreeWindow09Part0000DataPage073.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  38398).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 74 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 74 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 76)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage074.rows ++
      (Merge09Part0001DataPage075.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage074.rows ++
    Merge09Part0001DataPage075.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage074.rows_length,
      Merge09Part0001DataPage075.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 37315).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 38398).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice075

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice076

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  37827).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 73 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 73 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 75)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage073.rows ++
      (DegreeWindow09Part0000DataPage074.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage073.rows ++
    DegreeWindow09Part0000DataPage074.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage073.rows_length,
      DegreeWindow09Part0000DataPage074.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  38910).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 75 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 75 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 77)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage075.rows ++
      (Merge09Part0001DataPage076.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage075.rows ++
    Merge09Part0001DataPage076.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage075.rows_length,
      Merge09Part0001DataPage076.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 37827).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 38910).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice076

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice077

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  38339).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 74 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 74 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 76)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage074.rows ++
      (DegreeWindow09Part0000DataPage075.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage074.rows ++
    DegreeWindow09Part0000DataPage075.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage074.rows_length,
      DegreeWindow09Part0000DataPage075.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  39422).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 76 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 76 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 78)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage076.rows ++
      (Merge09Part0001DataPage077.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage076.rows ++
    Merge09Part0001DataPage077.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage076.rows_length,
      Merge09Part0001DataPage077.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 38339).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 39422).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice077
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject078To085 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice078

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  38851).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 75 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 75 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 77)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage075.rows ++
      (DegreeWindow09Part0000DataPage076.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage075.rows ++
    DegreeWindow09Part0000DataPage076.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage075.rows_length,
      DegreeWindow09Part0000DataPage076.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  39934).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 77 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 77 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 79)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage077.rows ++
      (Merge09Part0001DataPage078.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage077.rows ++
    Merge09Part0001DataPage078.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage077.rows_length,
      Merge09Part0001DataPage078.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 38851).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 39934).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice078

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice079

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  39363).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 76 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 76 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 78)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage076.rows ++
      (DegreeWindow09Part0000DataPage077.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage076.rows ++
    DegreeWindow09Part0000DataPage077.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage076.rows_length,
      DegreeWindow09Part0000DataPage077.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  40446).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 78 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 78 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 80)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage078.rows ++
      (Merge09Part0001DataPage079.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage078.rows ++
    Merge09Part0001DataPage079.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage078.rows_length,
      Merge09Part0001DataPage079.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 39363).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 40446).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice079

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice080

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  39875).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 77 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 77 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 79)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage077.rows ++
      (DegreeWindow09Part0000DataPage078.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage077.rows ++
    DegreeWindow09Part0000DataPage078.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage077.rows_length,
      DegreeWindow09Part0000DataPage078.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  40958).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 79 + 510)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 79 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 81)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage079.rows ++
      (Merge09Part0001DataPage080.rows ++ remaining)).drop 510).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage079.rows ++
    Merge09Part0001DataPage080.rows) remaining 510 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage079.rows_length,
      Merge09Part0001DataPage080.rows_length, Nat.reduceAdd] using
      (show 510 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 39875).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 40958).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice080

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice081

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  40387).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 78 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 78 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 80)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage078.rows ++
      (DegreeWindow09Part0000DataPage079.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage078.rows ++
    DegreeWindow09Part0000DataPage079.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage078.rows_length,
      DegreeWindow09Part0000DataPage079.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  41470).take 511) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 80 + 510)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 80 510 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 82)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage080.rows ++
      (Merge09Part0001DataPage081.rows ++ remaining)).drop 510).take 511) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage080.rows ++
    Merge09Part0001DataPage081.rows) remaining 510 511 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage080.rows_length,
      Merge09Part0001DataPage081.rows_length, Nat.reduceAdd] using
      (show 510 + 511 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 40387).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 41470).take
      511) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice081

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice082

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  40899).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 79 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 79 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 81)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage079.rows ++
      (DegreeWindow09Part0000DataPage080.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage079.rows ++
    DegreeWindow09Part0000DataPage080.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage079.rows_length,
      DegreeWindow09Part0000DataPage080.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  41981).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 81 + 509)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 81 509 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 83)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage081.rows ++
      (Merge09Part0001DataPage082.rows ++ remaining)).drop 509).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage081.rows ++
    Merge09Part0001DataPage082.rows) remaining 509 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage081.rows_length,
      Merge09Part0001DataPage082.rows_length, Nat.reduceAdd] using
      (show 509 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 40899).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 41981).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice082

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  41411).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 80 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 80 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 82)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage080.rows ++
      (DegreeWindow09Part0000DataPage081.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage080.rows ++
    DegreeWindow09Part0000DataPage081.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage080.rows_length,
      DegreeWindow09Part0000DataPage081.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  42493).take 511) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 82 + 509)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 82 509 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 84)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage082.rows ++
      (Merge09Part0001DataPage083.rows ++ remaining)).drop 509).take 511) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage082.rows ++
    Merge09Part0001DataPage083.rows) remaining 509 511 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage082.rows_length,
      Merge09Part0001DataPage083.rows_length, Nat.reduceAdd] using
      (show 509 + 511 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 41411).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 42493).take
      511) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice084

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  41923).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 81 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 81 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 83)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage081.rows ++
      (DegreeWindow09Part0000DataPage082.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage081.rows ++
    DegreeWindow09Part0000DataPage082.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage081.rows_length,
      DegreeWindow09Part0000DataPage082.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  43004).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 83 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 83 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 85)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage083.rows ++
      (Merge09Part0001DataPage084.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage083.rows ++
    Merge09Part0001DataPage084.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage083.rows_length,
      Merge09Part0001DataPage084.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 41923).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 43004).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice084

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice085

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  42435).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 82 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 82 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 84)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage082.rows ++
      (DegreeWindow09Part0000DataPage083.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage082.rows ++
    DegreeWindow09Part0000DataPage083.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage082.rows_length,
      DegreeWindow09Part0000DataPage083.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  43516).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 84 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 84 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 86)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage084.rows ++
      (Merge09Part0001DataPage085.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage084.rows ++
    Merge09Part0001DataPage085.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage084.rows_length,
      Merge09Part0001DataPage085.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 42435).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 43516).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice085
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject086To093 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice086

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  42947).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 83 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 83 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 85)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage083.rows ++
      (DegreeWindow09Part0000DataPage084.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage083.rows ++
    DegreeWindow09Part0000DataPage084.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage083.rows_length,
      DegreeWindow09Part0000DataPage084.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  44028).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 85 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 85 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 87)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage085.rows ++
      (Merge09Part0001DataPage086.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage085.rows ++
    Merge09Part0001DataPage086.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage085.rows_length,
      Merge09Part0001DataPage086.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 42947).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 44028).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice086

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice087

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  43459).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 84 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 84 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 86)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage084.rows ++
      (DegreeWindow09Part0000DataPage085.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage084.rows ++
    DegreeWindow09Part0000DataPage085.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage084.rows_length,
      DegreeWindow09Part0000DataPage085.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  44540).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 86 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 86 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 88)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage086.rows ++
      (Merge09Part0001DataPage087.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage086.rows ++
    Merge09Part0001DataPage087.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage086.rows_length,
      Merge09Part0001DataPage087.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 43459).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 44540).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice087

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice088

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  43971).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 85 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 85 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 87)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage085.rows ++
      (DegreeWindow09Part0000DataPage086.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage085.rows ++
    DegreeWindow09Part0000DataPage086.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage085.rows_length,
      DegreeWindow09Part0000DataPage086.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  45052).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 87 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 87 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 89)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage087.rows ++
      (Merge09Part0001DataPage088.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage087.rows ++
    Merge09Part0001DataPage088.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage087.rows_length,
      Merge09Part0001DataPage088.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 43971).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 45052).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice088

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice089

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  44483).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 86 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 86 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 88)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage086.rows ++
      (DegreeWindow09Part0000DataPage087.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage086.rows ++
    DegreeWindow09Part0000DataPage087.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage086.rows_length,
      DegreeWindow09Part0000DataPage087.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  45564).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 88 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 88 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 90)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage088.rows ++
      (Merge09Part0001DataPage089.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage088.rows ++
    Merge09Part0001DataPage089.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage088.rows_length,
      Merge09Part0001DataPage089.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 44483).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 45564).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice089

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice090

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  44995).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 87 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 87 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 89)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage087.rows ++
      (DegreeWindow09Part0000DataPage088.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage087.rows ++
    DegreeWindow09Part0000DataPage088.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage087.rows_length,
      DegreeWindow09Part0000DataPage088.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  46076).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 89 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 89 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 91)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage089.rows ++
      (Merge09Part0001DataPage090.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage089.rows ++
    Merge09Part0001DataPage090.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage089.rows_length,
      Merge09Part0001DataPage090.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 44995).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 46076).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice090

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice091

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  45507).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 88 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 88 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 90)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage088.rows ++
      (DegreeWindow09Part0000DataPage089.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage088.rows ++
    DegreeWindow09Part0000DataPage089.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage088.rows_length,
      DegreeWindow09Part0000DataPage089.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  46588).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 90 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 90 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 92)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage090.rows ++
      (Merge09Part0001DataPage091.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage090.rows ++
    Merge09Part0001DataPage091.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage090.rows_length,
      Merge09Part0001DataPage091.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 45507).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 46588).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice091

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice092

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  46019).take 512) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 89 + 451)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 89 451 (by decide)]
  let remaining := DataOnlyMerge.gather (DegreeWindow09Part0000DataTable.fullPages.drop 91)
    DegreeWindow09Part0000DataTable.lastPage
  change (((DegreeWindow09Part0000DataPage089.rows ++
      (DegreeWindow09Part0000DataPage090.rows ++ remaining)).drop 451).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (DegreeWindow09Part0000DataPage089.rows ++
    DegreeWindow09Part0000DataPage090.rows) remaining 451 512 ?_).trans ?_
  · simpa only [List.length_append, DegreeWindow09Part0000DataPage089.rows_length,
      DegreeWindow09Part0000DataPage090.rows_length, Nat.reduceAdd] using
      (show 451 + 512 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  47100).take 512) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 91 + 508)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 91 508 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge09Part0001DataTable.fullPages.drop 93)
    Merge09Part0001DataTable.lastPage
  change (((Merge09Part0001DataPage091.rows ++
      (Merge09Part0001DataPage092.rows ++ remaining)).drop 508).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge09Part0001DataPage091.rows ++
    Merge09Part0001DataPage092.rows) remaining 508 512 ?_).trans ?_
  · simpa only [List.length_append, Merge09Part0001DataPage091.rows_length,
      Merge09Part0001DataPage092.rows_length, Nat.reduceAdd] using
      (show 508 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 46019).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 47100).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice092

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice093

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  46531).take 287) = leftDataWindow := by
  rw [DegreeWindow09Part0000DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage).drop (512 * 90 + 451)).take 287 = _
  rw [DataOnlyMerge.dropFullPagesOffset DegreeWindow09Part0000DataTable.fullPages
    DegreeWindow09Part0000DataTable.lastPage 90 451 (by decide)]
  rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  47612).take 287) = rightDataWindow := by
  rw [Merge09Part0001DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage).drop (512 * 92 + 508)).take 287 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge09Part0001DataTable.fullPages
    Merge09Part0001DataTable.lastPage 92 508 (by decide)]
  rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 574
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 46531).take
      287) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 47612).take
      287) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 574) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice093
end
end
