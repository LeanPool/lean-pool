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
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  27802).take 500) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 54 + 154)).take 500 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 54 154 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 56)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage054.rows ++
      (Merge06Part0014DataPage055.rows ++ remaining)).drop 154).take 500) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage054.rows ++
    Merge06Part0014DataPage055.rows) remaining 154 500 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage054.rows_length,
      Merge06Part0014DataPage055.rows_length, Nat.reduceAdd] using
      (show 154 + 500 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  39657).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 77 + 233)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 77 233 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 79)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage077.rows ++
      (Merge05Part0030DataPage078.rows ++ remaining)).drop 233).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage077.rows ++
    Merge05Part0030DataPage078.rows) remaining 233 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage077.rows_length,
      Merge05Part0030DataPage078.rows_length, Nat.reduceAdd] using
      (show 233 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 27802).take 500)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 39657).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  28302).take 478) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 55 + 142)).take 478 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 55 142 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 57)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage055.rows ++
      (Merge06Part0014DataPage056.rows ++ remaining)).drop 142).take 478) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage055.rows ++
    Merge06Part0014DataPage056.rows) remaining 142 478 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage055.rows_length,
      Merge06Part0014DataPage056.rows_length, Nat.reduceAdd] using
      (show 142 + 478 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  40169).take 494) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 78 + 233)).take 494 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 78 233 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 80)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage078.rows ++
      (Merge05Part0030DataPage079.rows ++ remaining)).drop 233).take 494) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage078.rows ++
    Merge05Part0030DataPage079.rows) remaining 233 494 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage078.rows_length,
      Merge05Part0030DataPage079.rows_length, Nat.reduceAdd] using
      (show 233 + 494 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 28302).take 478)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 40169).take 494) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  28780).take 481) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 56 + 108)).take 481 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 56 108 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 58)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage056.rows ++
      (Merge06Part0014DataPage057.rows ++ remaining)).drop 108).take 481) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage056.rows ++
    Merge06Part0014DataPage057.rows) remaining 108 481 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage056.rows_length,
      Merge06Part0014DataPage057.rows_length, Nat.reduceAdd] using
      (show 108 + 481 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  40663).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 79 + 215)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 79 215 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 81)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage079.rows ++
      (Merge05Part0030DataPage080.rows ++ remaining)).drop 215).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage079.rows ++
    Merge05Part0030DataPage080.rows) remaining 215 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage079.rows_length,
      Merge05Part0030DataPage080.rows_length, Nat.reduceAdd] using
      (show 215 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 28780).take 481)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 40663).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  29261).take 451) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 57 + 77)).take 451 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 57 77 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 59)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage057.rows ++
      (Merge06Part0014DataPage058.rows ++ remaining)).drop 77).take 451) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage057.rows ++
    Merge06Part0014DataPage058.rows) remaining 77 451 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage057.rows_length,
      Merge06Part0014DataPage058.rows_length, Nat.reduceAdd] using
      (show 77 + 451 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  41175).take 492) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 80 + 215)).take 492 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 80 215 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 82)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage080.rows ++
      (Merge05Part0030DataPage081.rows ++ remaining)).drop 215).take 492) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage080.rows ++
    Merge05Part0030DataPage081.rows) remaining 215 492 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage080.rows_length,
      Merge05Part0030DataPage081.rows_length, Nat.reduceAdd] using
      (show 215 + 492 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 29261).take 451)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 41175).take 492) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  29712).take 482) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 58 + 16)).take 482 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 58 16 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 59)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage058.rows ++ remaining).drop 16).take 482) = _
  refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage058.rows
    remaining 16 482 ?_).trans ?_
  · simpa only [Merge06Part0014DataPage058.rows_length] using
      (show 16 + 482 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  41667).take 494) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 81 + 195)).take 494 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 81 195 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 83)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage081.rows ++
      (Merge05Part0030DataPage082.rows ++ remaining)).drop 195).take 494) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage081.rows ++
    Merge05Part0030DataPage082.rows) remaining 195 494 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage081.rows_length,
      Merge05Part0030DataPage082.rows_length, Nat.reduceAdd] using
      (show 195 + 494 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 29712).take 482)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 41667).take 494) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  30194).take 449) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 58 + 498)).take 449 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 58 498 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 60)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage058.rows ++
      (Merge06Part0014DataPage059.rows ++ remaining)).drop 498).take 449) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage058.rows ++
    Merge06Part0014DataPage059.rows) remaining 498 449 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage058.rows_length,
      Merge06Part0014DataPage059.rows_length, Nat.reduceAdd] using
      (show 498 + 449 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  42161).take 455) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 82 + 177)).take 455 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 82 177 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 84)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage082.rows ++
      (Merge05Part0030DataPage083.rows ++ remaining)).drop 177).take 455) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage082.rows ++
    Merge05Part0030DataPage083.rows) remaining 177 455 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage082.rows_length,
      Merge05Part0030DataPage083.rows_length, Nat.reduceAdd] using
      (show 177 + 455 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 30194).take 449)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 42161).take 455) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  30643).take 490) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 59 + 435)).take 490 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 59 435 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 61)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage059.rows ++
      (Merge06Part0014DataPage060.rows ++ remaining)).drop 435).take 490) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage059.rows ++
    Merge06Part0014DataPage060.rows) remaining 435 490 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage059.rows_length,
      Merge06Part0014DataPage060.rows_length, Nat.reduceAdd] using
      (show 435 + 490 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  42616).take 428) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 83 + 120)).take 428 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 83 120 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 85)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage083.rows ++
      (Merge05Part0030DataPage084.rows ++ remaining)).drop 120).take 428) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage083.rows ++
    Merge05Part0030DataPage084.rows) remaining 120 428 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage083.rows_length,
      Merge05Part0030DataPage084.rows_length, Nat.reduceAdd] using
      (show 120 + 428 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 918
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 30643).take 490)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 42616).take 428) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 918) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  31133).take 484) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 60 + 413)).take 484 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 60 413 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 62)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage060.rows ++
      (Merge06Part0014DataPage061.rows ++ remaining)).drop 413).take 484) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage060.rows ++
    Merge06Part0014DataPage061.rows) remaining 413 484 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage060.rows_length,
      Merge06Part0014DataPage061.rows_length, Nat.reduceAdd] using
      (show 413 + 484 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  43044).take 409) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 84 + 36)).take 409 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 84 36 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 85)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage084.rows ++ remaining).drop 36).take 409) = _
  refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage084.rows
    remaining 36 409 ?_).trans ?_
  · simpa only [Merge05Part0030DataPage084.rows_length] using
      (show 36 + 409 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 31133).take 484)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 43044).take 409) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085
end
