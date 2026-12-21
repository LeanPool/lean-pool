/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice006
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice074

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  24143).take 381) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 47 + 79)).take 381 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 47 79 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 48)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage047.rows ++ remaining).drop 79).take 381) = _
  refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage047.rows
    remaining 79 381 ?_).trans ?_
  · simpa only [Merge06Part0014DataPage047.rows_length] using
      (show 79 + 381 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  35581).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 69 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 69 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 71)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage069.rows ++
      (Merge05Part0030DataPage070.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage069.rows ++
    Merge05Part0030DataPage070.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage069.rows_length,
      Merge05Part0030DataPage070.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 24143).take 381)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 35581).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  24524).take 446) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 47 + 460)).take 446 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 47 460 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 49)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage047.rows ++
      (Merge06Part0014DataPage048.rows ++ remaining)).drop 460).take 446) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage047.rows ++
    Merge06Part0014DataPage048.rows) remaining 460 446 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage047.rows_length,
      Merge06Part0014DataPage048.rows_length, Nat.reduceAdd] using
      (show 460 + 446 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  36093).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 70 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 70 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 72)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage070.rows ++
      (Merge05Part0030DataPage071.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage070.rows ++
    Merge05Part0030DataPage071.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage070.rows_length,
      Merge05Part0030DataPage071.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 24524).take 446)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 36093).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  24970).take 484) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 48 + 394)).take 484 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 48 394 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 50)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage048.rows ++
      (Merge06Part0014DataPage049.rows ++ remaining)).drop 394).take 484) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage048.rows ++
    Merge06Part0014DataPage049.rows) remaining 394 484 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage048.rows_length,
      Merge06Part0014DataPage049.rows_length, Nat.reduceAdd] using
      (show 394 + 484 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  36605).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 71 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 71 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 73)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage071.rows ++
      (Merge05Part0030DataPage072.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage071.rows ++
    Merge05Part0030DataPage072.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage071.rows_length,
      Merge05Part0030DataPage072.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 24970).take 484)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 36605).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  25454).take 484) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 49 + 366)).take 484 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 49 366 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 51)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage049.rows ++
      (Merge06Part0014DataPage050.rows ++ remaining)).drop 366).take 484) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage049.rows ++
    Merge06Part0014DataPage050.rows) remaining 366 484 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage049.rows_length,
      Merge06Part0014DataPage050.rows_length, Nat.reduceAdd] using
      (show 366 + 484 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  37117).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 72 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 72 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 74)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage072.rows ++
      (Merge05Part0030DataPage073.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage072.rows ++
    Merge05Part0030DataPage073.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage072.rows_length,
      Merge05Part0030DataPage073.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 25454).take 484)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 37117).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  25938).take 507) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 50 + 338)).take 507 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 50 338 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 52)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage050.rows ++
      (Merge06Part0014DataPage051.rows ++ remaining)).drop 338).take 507) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage050.rows ++
    Merge06Part0014DataPage051.rows) remaining 338 507 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage050.rows_length,
      Merge06Part0014DataPage051.rows_length, Nat.reduceAdd] using
      (show 338 + 507 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  37629).take 505) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 73 + 253)).take 505 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 73 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 75)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage073.rows ++
      (Merge05Part0030DataPage074.rows ++ remaining)).drop 253).take 505) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage073.rows ++
    Merge05Part0030DataPage074.rows) remaining 253 505 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage073.rows_length,
      Merge05Part0030DataPage074.rows_length, Nat.reduceAdd] using
      (show 253 + 505 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 25938).take 507)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 37629).take 505) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  26445).take 409) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 51 + 333)).take 409 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 51 333 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 53)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage051.rows ++
      (Merge06Part0014DataPage052.rows ++ remaining)).drop 333).take 409) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage051.rows ++
    Merge06Part0014DataPage052.rows) remaining 333 409 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage051.rows_length,
      Merge06Part0014DataPage052.rows_length, Nat.reduceAdd] using
      (show 333 + 409 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  38134).take 503) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 74 + 246)).take 503 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 74 246 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 76)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage074.rows ++
      (Merge05Part0030DataPage075.rows ++ remaining)).drop 246).take 503) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage074.rows ++
    Merge05Part0030DataPage075.rows) remaining 246 503 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage074.rows_length,
      Merge05Part0030DataPage075.rows_length, Nat.reduceAdd] using
      (show 246 + 503 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 912
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 26445).take 409)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 38134).take 503) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 912) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  26854).take 472) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 52 + 230)).take 472 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 52 230 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 54)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage052.rows ++
      (Merge06Part0014DataPage053.rows ++ remaining)).drop 230).take 472) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage052.rows ++
    Merge06Part0014DataPage053.rows) remaining 230 472 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage052.rows_length,
      Merge06Part0014DataPage053.rows_length, Nat.reduceAdd] using
      (show 230 + 472 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  38637).take 509) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 75 + 237)).take 509 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 75 237 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 77)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage075.rows ++
      (Merge05Part0030DataPage076.rows ++ remaining)).drop 237).take 509) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage075.rows ++
    Merge05Part0030DataPage076.rows) remaining 237 509 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage075.rows_length,
      Merge05Part0030DataPage076.rows_length, Nat.reduceAdd] using
      (show 237 + 509 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 981
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 26854).take 472)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 38637).take 509) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 981) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  27326).take 476) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 53 + 190)).take 476 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 53 190 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 55)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage053.rows ++
      (Merge06Part0014DataPage054.rows ++ remaining)).drop 190).take 476) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage053.rows ++
    Merge06Part0014DataPage054.rows) remaining 190 476 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage053.rows_length,
      Merge06Part0014DataPage054.rows_length, Nat.reduceAdd] using
      (show 190 + 476 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  39146).take 511) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 76 + 234)).take 511 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 76 234 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 78)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage076.rows ++
      (Merge05Part0030DataPage077.rows ++ remaining)).drop 234).take 511) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage076.rows ++
    Merge05Part0030DataPage077.rows) remaining 234 511 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage076.rows_length,
      Merge05Part0030DataPage077.rows_length, Nat.reduceAdd] using
      (show 234 + 511 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 27326).take 476)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 39146).take 511) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077
end
