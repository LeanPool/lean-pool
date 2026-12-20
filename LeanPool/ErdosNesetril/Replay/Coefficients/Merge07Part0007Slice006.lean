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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0006DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataPage024
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataPage048
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataPage048
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataPage072

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge07Part0007Slice006 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage006.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage007.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage008.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage009.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage010.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage011.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows).drop 0).take 108
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 620
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage012.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows).drop 108).take 337
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 849
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage013.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows).drop 445).take 261
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 773
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage014.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows).drop 194).take 36
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 548
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage015.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows).drop 230).take 78
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 590
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage016.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows).drop 308).take 362
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 874
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage017.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows).drop 158).take 409
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 921
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage018.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows).drop 55).take 428
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage019.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows).drop 483).take 136
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 648
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage020.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows).drop 107).take 314
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 826
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage021.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows).drop 421).take 373
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 885
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage022.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows).drop 282).take 498
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1010
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022
end
end

/- ENReplay.Coefficients.Merge07Part0007Slice023 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage023.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows).drop 268).take 492
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1004
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage024.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows).drop 248).take 445
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 957
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage025.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows).drop 181).take 443
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 955
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage026.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows).drop 112).take 440
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 952
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage027.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows).drop 40).take 458
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage028.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows).drop 498).take 486
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 998
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage029.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows).drop 472).take 355
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 867
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage030.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows).drop 315).take 485
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 997
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage031.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows).drop 288).take 382
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 894
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage032.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows).drop 158).take 418
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 930
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage033.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows).drop 64).take 377
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 889
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage034.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows).drop 441).take 437
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows).drop 0).take 511

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 948
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage035.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows).drop 366).take 500
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows).drop 511).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage036.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows).drop 354).take 489
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows).drop 511).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1001
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage037.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows).drop 331).take 494
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows).drop 511).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1006
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage038.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows).drop 313).take 491
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows).drop 511).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1003
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage039.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows).drop 292).take 509
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows).drop 511).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039
end
end

/- ENReplay.Coefficients.Merge07Part0007Slice040 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage040.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows).drop 289).take 437
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows).drop 511).take 507

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 944
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage041.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows).drop 214).take 456
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows).drop 506).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 968
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage042.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows).drop 158).take 478
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows).drop 506).take 511

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 989
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage043.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows).drop 124).take 486
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows).drop 505).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 998
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage044.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows).drop 98).take 464
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows).drop 505).take 510

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage045.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows).drop 50).take 486
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows).drop 503).take 493

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage046.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows).drop 24).take 461
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows).drop 484).take 511

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage047.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows).drop 485).take 467
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows).drop 483).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage048.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows).drop 440).take 440
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows).drop 483).take 511

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage049.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows).drop 368).take 451
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows).drop 482).take 509

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 960
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage050.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows).drop 307).take 462
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows).drop 479).take 488

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 950
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage051.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows).drop 257).take 419
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows).drop 455).take 494

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage052.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows).drop 164).take 376
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows).drop 437).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 888
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage053.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows).drop 28).take 505
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows).drop 437).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage054.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows).drop 21).take 477
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows).drop 437).take 509

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 986
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage055.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows).drop 498).take 441
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows).drop 434).take 511

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 952
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage056.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows).drop 427).take 476
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows).drop 433).take 493

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 969
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056
end
end

/- ENReplay.Coefficients.Merge07Part0007Slice057 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage057.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows).drop 391).take 474
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows).drop 414).take 501

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 975
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage058.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows).drop 353).take 474
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows).drop 403).take 484

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage059.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows).drop 315).take 421
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows).drop 375).take 510

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 931
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage060.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows).drop 224).take 468
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows).drop 373).take 482

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 950
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage061.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows).drop 180).take 498
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows).drop 343).take 465

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage062.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows).drop 166).take 242
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows).drop 296).take 469

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 711
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage063.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows).drop 408).take 258
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 770
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage064.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows).drop 154).take 371
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage065.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows).drop 13).take 334
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 846
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage066.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows).drop 347).take 453
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage067.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows).drop 288).take 452
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 964
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage068.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows).drop 228).take 483
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 995
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage069.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows).drop 199).take 392
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage070.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows).drop 79).take 381
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage071.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows).drop 460).take 446
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage072.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows).drop 394).take 484
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage073.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows).drop 366).take 484
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows).drop 253).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073
end
end
