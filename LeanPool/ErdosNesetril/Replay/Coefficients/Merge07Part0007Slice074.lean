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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataPage048
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataPage048
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataPage072
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0006DataPage000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage060
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataPage012

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge07Part0007Slice074 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage074.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows).drop 338).take 507
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows).drop 253).take 505

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage075.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows).drop 333).take 409
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows).drop 246).take 503

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 912
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage076.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows).drop 230).take 472
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows).drop 237).take 509

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 981
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage077.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows).drop 190).take 476
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows).drop 234).take 511

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage078.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows).drop 154).take 500
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows).drop 233).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage079.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows).drop 142).take 478
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows).drop 233).take 494

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage080.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows).drop 108).take 481
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows).drop 215).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage081.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows).drop 77).take 451
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows).drop 215).take 492

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage082.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows).drop 16).take 482
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows).drop 195).take 494

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage083.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows).drop 498).take 449
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows).drop 177).take 455

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage084.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows).drop 435).take 490
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows).drop 120).take 428

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 918
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage085.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows).drop 413).take 484
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows).drop 36).take 409

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage086.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows).drop 385).take 449
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows).drop 445).take 442

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 891
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage087.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows).drop 322).take 464
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows).drop 375).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage088.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows).drop 274).take 462
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows).drop 375).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage089.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows).drop 224).take 454
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows).drop 375).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage090.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows).drop 166).take 454
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows).drop 375).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090
end
end

/- ENReplay.Coefficients.Merge07Part0007Slice091 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage091.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows).drop 108).take 491
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows).drop 375).take 262

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 753
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage092.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows).drop 87).take 487
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows).drop 125).take 382

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 869
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092
end

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage093.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows).drop 62).take 252
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows).drop 507).take 24

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 276
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage000.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage001.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage002.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage003.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage004.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage005.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage006.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage007.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage008.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage009.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage010.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage011.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage012.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage013.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms := []
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage014.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014
end
end
