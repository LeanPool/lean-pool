/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice071

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/


@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  33067).take 310) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 64 + 299)).take 310 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 64 299 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 66)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage064.rows ++
      (Merge08Part0002DataPage065.rows ++ remaining)).drop 299).take 310) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage064.rows ++
    Merge08Part0002DataPage065.rows) remaining 299 310 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage064.rows_length,
      Merge08Part0002DataPage065.rows_length, Nat.reduceAdd] using
      (show 299 + 310 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  44032).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 86 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 86 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 87)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage086.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage086.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage086.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 822
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 33067).take 310)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 44032).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 822) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  33377).take 401) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 65 + 97)).take 401 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 65 97 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 66)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage065.rows ++ remaining).drop 97).take 401) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage065.rows
    remaining 97 401 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage065.rows_length] using
      (show 97 + 401 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  44544).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 87 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 87 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 88)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage087.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage087.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage087.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 33377).take 401)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 44544).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  33778).take 412) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 65 + 498)).take 412 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 65 498 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 67)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage065.rows ++
      (Merge08Part0002DataPage066.rows ++ remaining)).drop 498).take 412) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage065.rows ++
    Merge08Part0002DataPage066.rows) remaining 498 412 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage065.rows_length,
      Merge08Part0002DataPage066.rows_length, Nat.reduceAdd] using
      (show 498 + 412 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  45056).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 88 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 88 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 89)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage088.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage088.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage088.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 33778).take 412)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 45056).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  34190).take 356) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 66 + 398)).take 356 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 66 398 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 68)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage066.rows ++
      (Merge08Part0002DataPage067.rows ++ remaining)).drop 398).take 356) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage066.rows ++
    Merge08Part0002DataPage067.rows) remaining 398 356 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage066.rows_length,
      Merge08Part0002DataPage067.rows_length, Nat.reduceAdd] using
      (show 398 + 356 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  45568).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 89 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 89 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 90)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage089.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage089.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage089.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 868
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 34190).take 356)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 45568).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 868) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  34546).take 358) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 67 + 242)).take 358 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 67 242 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 69)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage067.rows ++
      (Merge08Part0002DataPage068.rows ++ remaining)).drop 242).take 358) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage067.rows ++
    Merge08Part0002DataPage068.rows) remaining 242 358 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage067.rows_length,
      Merge08Part0002DataPage068.rows_length, Nat.reduceAdd] using
      (show 242 + 358 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  46080).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 90 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 90 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 91)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage090.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage090.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage090.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 870
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 34546).take 358)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 46080).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 870) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  34904).take 354) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 68 + 88)).take 354 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 68 88 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 69)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage068.rows ++ remaining).drop 88).take 354) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage068.rows
    remaining 88 354 ?_).trans ?_
  · simpa only [Merge08Part0002DataPage068.rows_length] using
      (show 88 + 354 ≤ 512 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  46592).take 512) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 91 + 0)).take 512 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 91 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 92)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage091.rows ++ remaining).drop 0).take 512) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage091.rows
    remaining 0 512 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage091.rows_length] using
      (show 0 + 512 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 866
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 34904).take 354)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 46592).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 866) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  35258).take 426) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 68 + 442)).take 426 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 68 442 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 70)
    Merge08Part0002DataTable.lastPage
  change (((Merge08Part0002DataPage068.rows ++
      (Merge08Part0002DataPage069.rows ++ remaining)).drop 442).take 426) = _
  rw [← List.append_assoc]
  refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage068.rows ++
    Merge08Part0002DataPage069.rows) remaining 442 426 ?_).trans ?_
  · simpa only [List.length_append, Merge08Part0002DataPage068.rows_length,
      Merge08Part0002DataPage069.rows_length, Nat.reduceAdd] using
      (show 442 + 426 ≤ 1024 from by decide)
  · rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  47104).take 494) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 92 + 0)).take 494 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 92 0 (by decide)]
  let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 93)
    Merge08Part0003DataTable.lastPage
  change (((Merge08Part0003DataPage092.rows ++ remaining).drop 0).take 494) = _
  refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage092.rows
    remaining 0 494 ?_).trans ?_
  · simpa only [Merge08Part0003DataPage092.rows_length] using
      (show 0 + 494 ≤ 512 from by decide)
  · rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 920
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 35258).take 426)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 47104).take 494) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 920) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  35684).take 229) = leftDataWindow := by
  rw [Merge08Part0002DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage).drop (512 * 69 + 356)).take 229 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
    Merge08Part0002DataTable.lastPage 69 356 (by decide)]
  rfl

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  47598).take 271) = rightDataWindow := by
  rw [Merge08Part0003DataTable.rows_eq_gather]
  change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage).drop (512 * 92 + 494)).take 271 = _
  rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
    Merge08Part0003DataTable.lastPage 92 494 (by decide)]
  rfl

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 500
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 35684).take 229)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 47598).take 271) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 500) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093
end
