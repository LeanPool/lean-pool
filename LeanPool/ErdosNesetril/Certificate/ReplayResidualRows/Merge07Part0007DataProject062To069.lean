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

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  21158).take 242) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 41 + 166)).take 242 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 41 166 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 42)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage041.rows ++ remaining).drop 166).take 242) = _
  refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage041.rows
    remaining 166 242 ?_).trans ?_
  · simpa only [Merge06Part0014DataPage041.rows_length] using
      (show 166 + 242 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  31528).take 469) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 61 + 296)).take 469 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 61 296 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 63)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage061.rows ++
      (Merge05Part0030DataPage062.rows ++ remaining)).drop 296).take 469) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage061.rows ++
    Merge05Part0030DataPage062.rows) remaining 296 469 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage061.rows_length,
      Merge05Part0030DataPage062.rows_length, Nat.reduceAdd] using
      (show 296 + 469 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 711
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 21158).take 242)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 31528).take 469) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 711) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  21400).take 258) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 41 + 408)).take 258 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 41 408 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 43)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage041.rows ++
      (Merge06Part0014DataPage042.rows ++ remaining)).drop 408).take 258) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage041.rows ++
    Merge06Part0014DataPage042.rows) remaining 408 258 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage041.rows_length,
      Merge06Part0014DataPage042.rows_length, Nat.reduceAdd] using
      (show 408 + 258 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  31997).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 62 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 62 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 64)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage062.rows ++
      (Merge05Part0030DataPage063.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage062.rows ++
    Merge05Part0030DataPage063.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage062.rows_length,
      Merge05Part0030DataPage063.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 770
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 21400).take 258)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 31997).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 770) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  21658).take 371) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 42 + 154)).take 371 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 42 154 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 44)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage042.rows ++
      (Merge06Part0014DataPage043.rows ++ remaining)).drop 154).take 371) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage042.rows ++
    Merge06Part0014DataPage043.rows) remaining 154 371 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage042.rows_length,
      Merge06Part0014DataPage043.rows_length, Nat.reduceAdd] using
      (show 154 + 371 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  32509).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 63 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 63 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 65)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage063.rows ++
      (Merge05Part0030DataPage064.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage063.rows ++
    Merge05Part0030DataPage064.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage063.rows_length,
      Merge05Part0030DataPage064.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 21658).take 371)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 32509).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  22029).take 334) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 43 + 13)).take 334 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 43 13 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 44)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage043.rows ++ remaining).drop 13).take 334) = _
  refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage043.rows
    remaining 13 334 ?_).trans ?_
  · simpa only [Merge06Part0014DataPage043.rows_length] using
      (show 13 + 334 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  33021).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 64 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 64 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 66)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage064.rows ++
      (Merge05Part0030DataPage065.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage064.rows ++
    Merge05Part0030DataPage065.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage064.rows_length,
      Merge05Part0030DataPage065.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 846
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 22029).take 334)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 33021).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 846) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  22363).take 453) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 43 + 347)).take 453 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 43 347 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 45)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage043.rows ++
      (Merge06Part0014DataPage044.rows ++ remaining)).drop 347).take 453) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage043.rows ++
    Merge06Part0014DataPage044.rows) remaining 347 453 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage043.rows_length,
      Merge06Part0014DataPage044.rows_length, Nat.reduceAdd] using
      (show 347 + 453 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  33533).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 65 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 65 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 67)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage065.rows ++
      (Merge05Part0030DataPage066.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage065.rows ++
    Merge05Part0030DataPage066.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage065.rows_length,
      Merge05Part0030DataPage066.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 22363).take 453)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 33533).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  22816).take 452) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 44 + 288)).take 452 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 44 288 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 46)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage044.rows ++
      (Merge06Part0014DataPage045.rows ++ remaining)).drop 288).take 452) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage044.rows ++
    Merge06Part0014DataPage045.rows) remaining 288 452 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage044.rows_length,
      Merge06Part0014DataPage045.rows_length, Nat.reduceAdd] using
      (show 288 + 452 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  34045).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 66 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 66 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 68)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage066.rows ++
      (Merge05Part0030DataPage067.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage066.rows ++
    Merge05Part0030DataPage067.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage066.rows_length,
      Merge05Part0030DataPage067.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 964
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 22816).take 452)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 34045).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 964) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  23268).take 483) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 45 + 228)).take 483 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 45 228 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 47)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage045.rows ++
      (Merge06Part0014DataPage046.rows ++ remaining)).drop 228).take 483) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage045.rows ++
    Merge06Part0014DataPage046.rows) remaining 228 483 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage045.rows_length,
      Merge06Part0014DataPage046.rows_length, Nat.reduceAdd] using
      (show 228 + 483 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  34557).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 67 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 67 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 69)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage067.rows ++
      (Merge05Part0030DataPage068.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage067.rows ++
    Merge05Part0030DataPage068.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage067.rows_length,
      Merge05Part0030DataPage068.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 995
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 23268).take 483)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 34557).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 995) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  23751).take 392) = leftDataWindow := by
  rw [Merge06Part0014DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage).drop (512 * 46 + 199)).take 392 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
    Merge06Part0014DataTable.lastPage 46 199 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 48)
    Merge06Part0014DataTable.lastPage
  change (((Merge06Part0014DataPage046.rows ++
      (Merge06Part0014DataPage047.rows ++ remaining)).drop 199).take 392) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage046.rows ++
    Merge06Part0014DataPage047.rows) remaining 199 392 ?_).trans ?_
  · simpa only [List.length_append, Merge06Part0014DataPage046.rows_length,
      Merge06Part0014DataPage047.rows_length, Nat.reduceAdd] using
      (show 199 + 392 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  35069).take 512) = rightDataWindow := by
  rw [Merge05Part0030DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage).drop (512 * 68 + 253)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
    Merge05Part0030DataTable.lastPage 68 253 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 70)
    Merge05Part0030DataTable.lastPage
  change (((Merge05Part0030DataPage068.rows ++
      (Merge05Part0030DataPage069.rows ++ remaining)).drop 253).take 512) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage068.rows ++
    Merge05Part0030DataPage069.rows) remaining 253 512 ?_).trans ?_
  · simpa only [List.length_append, Merge05Part0030DataPage068.rows_length,
      Merge05Part0030DataPage069.rows_length, Nat.reduceAdd] using
      (show 253 + 512 ≤ 1024 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 23751).take 392)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 35069).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069
end
