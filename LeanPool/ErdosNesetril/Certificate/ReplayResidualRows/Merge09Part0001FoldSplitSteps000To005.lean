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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0003Slice083
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps022To029

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge09Part0001DataProject014To021 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 6479).take 412)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 7168).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    6479).take 412) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 12 + 335)).take 412 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 12 335 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 14)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage012.rows ++
        (Merge08Part0002DataPage013.rows ++ remaining)).drop 335).take 412) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage012.rows ++
      Merge08Part0002DataPage013.rows) remaining 335 412 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage012.rows_length,
        Merge08Part0002DataPage013.rows_length, Nat.reduceAdd] using
        (show 335 + 412 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    7168).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 14 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 14 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 15)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage014.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage014.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage014.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 967
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 6891).take 455)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 7680).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    6891).take 455) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 13 + 235)).take 455 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 13 235 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 15)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage013.rows ++
        (Merge08Part0002DataPage014.rows ++ remaining)).drop 235).take 455) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage013.rows ++
      Merge08Part0002DataPage014.rows) remaining 235 455 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage013.rows_length,
        Merge08Part0002DataPage014.rows_length, Nat.reduceAdd] using
        (show 235 + 455 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    7680).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 15 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 15 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 16)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage015.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage015.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage015.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 967) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 7346).take 423)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 8192).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    7346).take 423) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 14 + 178)).take 423 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 14 178 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 16)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage014.rows ++
        (Merge08Part0002DataPage015.rows ++ remaining)).drop 178).take 423) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage014.rows ++
      Merge08Part0002DataPage015.rows) remaining 178 423 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage014.rows_length,
        Merge08Part0002DataPage015.rows_length, Nat.reduceAdd] using
        (show 178 + 423 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    8192).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 16 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 16 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 17)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage016.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage016.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage016.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 7769).take 447)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 8704).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    7769).take 447) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 15 + 89)).take 447 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 15 89 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 17)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage015.rows ++
        (Merge08Part0002DataPage016.rows ++ remaining)).drop 89).take 447) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage015.rows ++
      Merge08Part0002DataPage016.rows) remaining 89 447 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage015.rows_length,
        Merge08Part0002DataPage016.rows_length, Nat.reduceAdd] using
        (show 89 + 447 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    8704).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 17 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 17 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 18)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage017.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage017.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage017.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 8216).take 371)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 9216).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    8216).take 371) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 16 + 24)).take 371 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 16 24 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 17)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage016.rows ++ remaining).drop 24).take 371) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage016.rows
      remaining 24 371 ?_).trans ?_
    · simpa only [Merge08Part0002DataPage016.rows_length] using
        (show 24 + 371 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    9216).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 18 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 18 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 19)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage018.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage018.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage018.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 916
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 8587).take 404)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 9728).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    8587).take 404) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 16 + 395)).take 404 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 16 395 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 18)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage016.rows ++
        (Merge08Part0002DataPage017.rows ++ remaining)).drop 395).take 404) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage016.rows ++
      Merge08Part0002DataPage017.rows) remaining 395 404 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage016.rows_length,
        Merge08Part0002DataPage017.rows_length, Nat.reduceAdd] using
        (show 395 + 404 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    9728).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 19 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 19 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 20)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage019.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage019.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage019.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 916) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 8991).take 458)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 10240).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    8991).take 458) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 17 + 287)).take 458 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 17 287 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 19)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage017.rows ++
        (Merge08Part0002DataPage018.rows ++ remaining)).drop 287).take 458) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage017.rows ++
      Merge08Part0002DataPage018.rows) remaining 287 458 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage017.rows_length,
        Merge08Part0002DataPage018.rows_length, Nat.reduceAdd] using
        (show 287 + 458 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    10240).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 20 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 20 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 21)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage020.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage020.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage020.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 9449).take 428)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 10752).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    9449).take 428) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 18 + 233)).take 428 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 18 233 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 20)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage018.rows ++
        (Merge08Part0002DataPage019.rows ++ remaining)).drop 233).take 428) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage018.rows ++
      Merge08Part0002DataPage019.rows) remaining 233 428 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage018.rows_length,
        Merge08Part0002DataPage019.rows_length, Nat.reduceAdd] using
        (show 233 + 428 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    10752).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 21 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 21 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 22)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage021.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage021.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage021.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001DataProject006To013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 962
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 2944).take 450)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 3072).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    2944).take 450) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 5 + 384)).take 450 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 5 384 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 7)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage005.rows ++
        (Merge08Part0002DataPage006.rows ++ remaining)).drop 384).take 450) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage005.rows ++
      Merge08Part0002DataPage006.rows) remaining 384 450 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage005.rows_length,
        Merge08Part0002DataPage006.rows_length, Nat.reduceAdd] using
        (show 384 + 450 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    3072).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 6 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 6 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 7)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage006.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage006.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage006.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 962) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 906
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 3394).take 394)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 3584).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    3394).take 394) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 6 + 322)).take 394 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 6 322 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 8)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage006.rows ++
        (Merge08Part0002DataPage007.rows ++ remaining)).drop 322).take 394) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage006.rows ++
      Merge08Part0002DataPage007.rows) remaining 322 394 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage006.rows_length,
        Merge08Part0002DataPage007.rows_length, Nat.reduceAdd] using
        (show 322 + 394 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    3584).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 7 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 7 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 8)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage007.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage007.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage007.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 906) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 3788).take 422)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 4096).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    3788).take 422) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 7 + 204)).take 422 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 7 204 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 9)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage007.rows ++
        (Merge08Part0002DataPage008.rows ++ remaining)).drop 204).take 422) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage007.rows ++
      Merge08Part0002DataPage008.rows) remaining 204 422 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage007.rows_length,
        Merge08Part0002DataPage008.rows_length, Nat.reduceAdd] using
        (show 204 + 422 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    4096).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 8 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 8 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 9)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage008.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage008.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage008.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 4210).take 439)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 4608).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    4210).take 439) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 8 + 114)).take 439 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 8 114 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 10)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage008.rows ++
        (Merge08Part0002DataPage009.rows ++ remaining)).drop 114).take 439) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage008.rows ++
      Merge08Part0002DataPage009.rows) remaining 114 439 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage008.rows_length,
        Merge08Part0002DataPage009.rows_length, Nat.reduceAdd] using
        (show 114 + 439 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    4608).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 9 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 9 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 10)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage009.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage009.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage009.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 4649).take 475)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 5120).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    4649).take 475) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 9 + 41)).take 475 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 9 41 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 11)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage009.rows ++
        (Merge08Part0002DataPage010.rows ++ remaining)).drop 41).take 475) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage009.rows ++
      Merge08Part0002DataPage010.rows) remaining 41 475 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage009.rows_length,
        Merge08Part0002DataPage010.rows_length, Nat.reduceAdd] using
        (show 41 + 475 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    5120).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 10 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 10 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 11)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage010.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage010.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage010.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 992
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 5124).take 480)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 5632).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    5124).take 480) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 10 + 4)).take 480 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 10 4 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 11)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage010.rows ++ remaining).drop 4).take 480) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage010.rows
      remaining 4 480 ?_).trans ?_
    · simpa only [Merge08Part0002DataPage010.rows_length] using
        (show 4 + 480 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    5632).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 11 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 11 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 12)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage011.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage011.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage011.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 992) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 5604).take 422)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 6144).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    5604).take 422) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 10 + 484)).take 422 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 10 484 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 12)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage010.rows ++
        (Merge08Part0002DataPage011.rows ++ remaining)).drop 484).take 422) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage010.rows ++
      Merge08Part0002DataPage011.rows) remaining 484 422 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage010.rows_length,
        Merge08Part0002DataPage011.rows_length, Nat.reduceAdd] using
        (show 484 + 422 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    6144).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 12 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 12 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 13)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage012.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage012.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage012.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 6026).take 453)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 6656).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    6026).take 453) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 11 + 394)).take 453 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 11 394 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 13)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage011.rows ++
        (Merge08Part0002DataPage012.rows ++ remaining)).drop 394).take 453) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage011.rows ++
      Merge08Part0002DataPage012.rows) remaining 394 453 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage011.rows_length,
        Merge08Part0002DataPage012.rows_length, Nat.reduceAdd] using
        (show 394 + 453 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    6656).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 13 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 13 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 14)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage013.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage013.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage013.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001DataProject000To005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 0).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 0).take 512) = rows
      := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 0).take
    512) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 0 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 0 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 1)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage000.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage000.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0002DataPage000.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 0).take
    512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 0 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 0 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 1)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage000.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage000.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage000.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 512).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 512).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 512).take
    512) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 1 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 1 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 2)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage001.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage001.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0002DataPage001.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    512).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 1 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 1 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 2)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage001.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage001.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage001.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 1024).take 509)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 1024).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    1024).take 509) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 2 + 0)).take 509 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 2 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 3)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage002.rows ++ remaining).drop 0).take 509) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0002DataPage002.rows
      remaining 0 509 ?_).trans ?_
    · simpa only [Merge08Part0002DataPage002.rows_length] using
        (show 0 + 509 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    1024).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 2 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 2 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 3)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage002.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage002.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage002.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 1533).take 508)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 1536).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    1533).take 508) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 2 + 509)).take 508 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 2 509 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 4)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage002.rows ++
        (Merge08Part0002DataPage003.rows ++ remaining)).drop 509).take 508) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage002.rows ++
      Merge08Part0002DataPage003.rows) remaining 509 508 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage002.rows_length,
        Merge08Part0002DataPage003.rows_length, Nat.reduceAdd] using
        (show 509 + 508 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    1536).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 3 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 3 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 4)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage003.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage003.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage003.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 984
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 2041).take 472)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 2048).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    2041).take 472) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 3 + 505)).take 472 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 3 505 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 5)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage003.rows ++
        (Merge08Part0002DataPage004.rows ++ remaining)).drop 505).take 472) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage003.rows ++
      Merge08Part0002DataPage004.rows) remaining 505 472 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage003.rows_length,
        Merge08Part0002DataPage004.rows_length, Nat.reduceAdd] using
        (show 505 + 472 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    2048).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 4 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 4 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 5)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage004.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage004.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage004.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 984) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 2513).take 431)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 2560).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    2513).take 431) = leftDataWindow := by
    rw [Merge08Part0002DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage).drop (512 * 4 + 465)).take 431 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0002DataTable.fullPages
      Merge08Part0002DataTable.lastPage 4 465 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0002DataTable.fullPages.drop 6)
      Merge08Part0002DataTable.lastPage
    change (((Merge08Part0002DataPage004.rows ++
        (Merge08Part0002DataPage005.rows ++ remaining)).drop 465).take 431) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge08Part0002DataPage004.rows ++
      Merge08Part0002DataPage005.rows) remaining 465 431 ?_).trans ?_
    · simpa only [List.length_append, Merge08Part0002DataPage004.rows_length,
        Merge08Part0002DataPage005.rows_length, Nat.reduceAdd] using
        (show 465 + 431 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    2560).take 512) = rightDataWindow := by
    rw [Merge08Part0003DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage).drop (512 * 5 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge08Part0003DataTable.fullPages
      Merge08Part0003DataTable.lastPage 5 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge08Part0003DataTable.fullPages.drop 6)
      Merge08Part0003DataTable.lastPage
    change (((Merge08Part0003DataPage005.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge08Part0003DataPage005.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge08Part0003DataPage005.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps000To005 -/
section
/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps014To021 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit


theorem foldAt021 :
    prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 21)
      (leftInput.drop 9449) (rightInput.drop 10752) = rows := by
  change prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((428, 512) :: schedule.drop 22) (leftInput.drop 9449) (rightInput.drop 10752) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021.rows rows
    9449 10752 428 512 9877 11264 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 20)
      (leftInput.drop 8991) (rightInput.drop 10240) = rows := by
  change prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((458, 512) :: schedule.drop 21) (leftInput.drop 8991) (rightInput.drop 10240) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020.rows rows
    8991 10240 458 512 9449 10752 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020.checked)
    foldAt021

theorem foldAt019 :
    prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 19)
      (leftInput.drop 8587) (rightInput.drop 9728) = rows := by
  change prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((404, 512) :: schedule.drop 20) (leftInput.drop 8587) (rightInput.drop 9728) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019.rows rows
    8587 9728 404 512 8991 10240 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019.checked)
    foldAt020

theorem foldAt018 :
    prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 18)
      (leftInput.drop 8216) (rightInput.drop 9216) = rows := by
  change prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((371, 512) :: schedule.drop 19) (leftInput.drop 8216) (rightInput.drop 9216) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018.rows rows
    8216 9216 371 512 8587 9728 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 17)
      (leftInput.drop 7769) (rightInput.drop 8704) = rows := by
  change prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((447, 512) :: schedule.drop 18) (leftInput.drop 7769) (rightInput.drop 8704) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017.rows rows
    7769 8704 447 512 8216 9216 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 16)
      (leftInput.drop 7346) (rightInput.drop 8192) = rows := by
  change prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((423, 512) :: schedule.drop 17) (leftInput.drop 7346) (rightInput.drop 8192) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016.rows rows
    7346 8192 423 512 7769 8704 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 15)
      (leftInput.drop 6891) (rightInput.drop 7680) = rows := by
  change prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((455, 512) :: schedule.drop 16) (leftInput.drop 6891) (rightInput.drop 7680) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015.rows rows
    6891 7680 455 512 7346 8192 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 14)
      (leftInput.drop 6479) (rightInput.drop 7168) = rows := by
  change prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((412, 512) :: schedule.drop 15) (leftInput.drop 6479) (rightInput.drop 7168) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014.rows rows
    6479 7168 412 512 6891 7680 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014.checked)
    foldAt015

end EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps006To013 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit


theorem foldAt013 :
    prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 13)
      (leftInput.drop 6026) (rightInput.drop 6656) = rows := by
  change prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((453, 512) :: schedule.drop 14) (leftInput.drop 6026) (rightInput.drop 6656) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013.rows rows
    6026 6656 453 512 6479 7168 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 12)
      (leftInput.drop 5604) (rightInput.drop 6144) = rows := by
  change prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((422, 512) :: schedule.drop 13) (leftInput.drop 5604) (rightInput.drop 6144) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012.rows rows
    5604 6144 422 512 6026 6656 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012.checked)
    foldAt013

theorem foldAt011 :
    prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 11)
      (leftInput.drop 5124) (rightInput.drop 5632) = rows := by
  change prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((480, 512) :: schedule.drop 12) (leftInput.drop 5124) (rightInput.drop 5632) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011.rows rows
    5124 5632 480 512 5604 6144 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011.checked)
    foldAt012

theorem foldAt010 :
    prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 10)
      (leftInput.drop 4649) (rightInput.drop 5120) = rows := by
  change prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((475, 512) :: schedule.drop 11) (leftInput.drop 4649) (rightInput.drop 5120) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010.rows rows
    4649 5120 475 512 5124 5632 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 9)
      (leftInput.drop 4210) (rightInput.drop 4608) = rows := by
  change prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((439, 512) :: schedule.drop 10) (leftInput.drop 4210) (rightInput.drop 4608) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009.rows rows
    4210 4608 439 512 4649 5120 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 8)
      (leftInput.drop 3788) (rightInput.drop 4096) = rows := by
  change prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((422, 512) :: schedule.drop 9) (leftInput.drop 3788) (rightInput.drop 4096) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008.rows rows
    3788 4096 422 512 4210 4608 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 7)
      (leftInput.drop 3394) (rightInput.drop 3584) = rows := by
  change prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((394, 512) :: schedule.drop 8) (leftInput.drop 3394) (rightInput.drop 3584) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007.rows rows
    3394 3584 394 512 3788 4096 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 6)
      (leftInput.drop 2944) (rightInput.drop 3072) = rows := by
  change prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((450, 512) :: schedule.drop 7) (leftInput.drop 2944) (rightInput.drop 3072) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006.rows rows
    2944 3072 450 512 3394 3584 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006.checked)
    foldAt007

end EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps000To005 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit


theorem foldAt005 :
    prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 5)
      (leftInput.drop 2513) (rightInput.drop 2560) = rows := by
  change prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((431, 512) :: schedule.drop 6) (leftInput.drop 2513) (rightInput.drop 2560) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005.rows rows
    2513 2560 431 512 2944 3072 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 4)
      (leftInput.drop 2041) (rightInput.drop 2048) = rows := by
  change prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((472, 512) :: schedule.drop 5) (leftInput.drop 2041) (rightInput.drop 2048) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004.rows rows
    2041 2048 472 512 2513 2560 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004.checked)
    foldAt005

theorem foldAt003 :
    prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 3)
      (leftInput.drop 1533) (rightInput.drop 1536) = rows := by
  change prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((508, 512) :: schedule.drop 4) (leftInput.drop 1533) (rightInput.drop 1536) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003.rows rows
    1533 1536 508 512 2041 2048 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003.checked)
    foldAt004

theorem foldAt002 :
    prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 2)
      (leftInput.drop 1024) (rightInput.drop 1024) = rows := by
  change prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((509, 512) :: schedule.drop 3) (leftInput.drop 1024) (rightInput.drop 1024) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002.rows rows
    1024 1024 509 512 1533 1536 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 1)
      (leftInput.drop 512) (rightInput.drop 512) = rows := by
  change prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 2) (leftInput.drop 512) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001.rows rows
    512 512 512 512 1024 1024 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000.rows rows
    0 0 512 512 512 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit
end
end
end
