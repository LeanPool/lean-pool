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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataPage072
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0006DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage060
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataPage060

public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataPage000

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice083


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage083.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice083
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice084


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 292).take 11
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage084.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 523
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice084
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice085


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 303).take 13
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage085.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 525
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice085
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice086


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 316).take 17
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage086.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 529
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice086
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice087


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 333).take 46
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage087.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 558
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice087
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice088


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 379).take 45
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage088.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 557
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice088
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice089


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 424).take 20
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage089.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 532
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice089
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice090


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 444).take 21
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage090.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 533
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice090
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice091


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 465).take 3
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage091.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 515
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice091
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice092


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).drop 468).take 16
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage092.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 528
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice092
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice093


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage093.rows).drop 0).take 253

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 253
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice093
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows).drop 0).take 512
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows).drop 0).take 512
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows).drop 0).take 509
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows).drop 509).take 508
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows).drop 505).take 472
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 984
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows).drop 465).take 431
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows).drop 384).take 450
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 962
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006
end
