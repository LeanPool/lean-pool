/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayDataCore
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage060
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataPage012
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataPage024
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage036
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataPage048
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataPage060

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge09Part0001Slice007 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows).drop 322).take 394
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 906
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows).drop 204).take 422
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows).drop 114).take 439
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows).drop 41).take 475
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows).drop 4).take 480
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 992
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows).drop 484).take 422
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows).drop 394).take 453
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows).drop 335).take 412
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows).drop 235).take 455
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 967
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows).drop 178).take 423
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows).drop 89).take 447
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows).drop 24).take 371
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows).drop 395).take 404
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 916
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows).drop 287).take 458
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows).drop 233).take 428
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice022


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows).drop 149).take 465
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 977
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice022
end
end

/- ENReplay.Coefficients.Merge09Part0001Slice023 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice023


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows).drop 102).take 255
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 767
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice024


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows).drop 357).take 289
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 801
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice025


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows).drop 134).take 314
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 826
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice026


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows).drop 448).take 451
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice027


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows).drop 387).take 431
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice028


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows).drop 306).take 466
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 978
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice029


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows).drop 260).take 413
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 925
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice030


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows).drop 161).take 388
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 900
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice031


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows).drop 37).take 363
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 875
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice032


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows).drop 400).take 411
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 923
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice033


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows).drop 299).take 400
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 912
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice034


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows).drop 187).take 426
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 938
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice035


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows).drop 101).take 361
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 873
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice036


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows).drop 462).take 382
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 894
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice037


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows).drop 332).take 374
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 886
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice038


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows).drop 194).take 353
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 865
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice038
end
end

/- ENReplay.Coefficients.Merge09Part0001Slice039 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice039


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows).drop 35).take 411
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 923
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice039
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice040


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows).drop 446).take 445
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 957
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice040
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice041


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows).drop 379).take 354
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 866
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice041
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice042


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows).drop 221).take 415
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 927
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice042
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice043


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows).drop 124).take 420
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 932
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice043
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice044


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows).drop 32).take 317
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 829
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice044
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice045


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows).drop 349).take 321
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 833
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice045
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice046


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows).drop 158).take 311
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 823
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice046
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice047


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows).drop 469).take 357
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 869
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice047
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice048


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows).drop 314).take 269
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 781
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice048
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice049


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows).drop 71).take 266
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 778
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice049
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice050


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows).drop 337).take 308
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 820
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice050
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice051


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows).drop 133).take 198
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 710
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice051
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice052


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows).drop 331).take 313
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 825
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice052
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice053


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows).drop 132).take 342
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 854
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice053
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice054


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows).drop 474).take 304
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 816
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice054
end
end

/- ENReplay.Coefficients.Merge09Part0001Slice055 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice055


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows).drop 266).take 323
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 835
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice055
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice056


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows).drop 77).take 398
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 910
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice056
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice057


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows).drop 475).take 426
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 938
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice057
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice058


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows).drop 389).take 345
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 857
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice058
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice059


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows).drop 222).take 323
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 835
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice059
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice060


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows).drop 33).take 318
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 830
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice060
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice061


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows).drop 351).take 356
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 868
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice061
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows).drop 195).take 449
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 961
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows).drop 132).take 512
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows).drop 132).take 512
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows).drop 132).take 481
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows).drop 101).take 289
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 801
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows).drop 390).take 360
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 872
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows).drop 238).take 423
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows).drop 149).take 277
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 789
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows).drop 426).take 229
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 741
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070
end
end
