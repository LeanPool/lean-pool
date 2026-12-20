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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage036
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataPage060
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage060
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataPage048
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataPage072

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge09Part0001Slice071 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows).drop 143).take 359
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 871
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows).drop 502).take 374
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 886
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows).drop 364).take 426
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 938
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows).drop 278).take 467
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows).drop 233).take 231
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 743
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows).drop 464).take 298
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 810
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows).drop 250).take 395
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 907
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows).drop 133).take 381
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows).drop 2).take 297
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 809
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows).drop 299).take 366
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 878
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows).drop 153).take 340
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 852
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows).drop 493).take 416
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 928
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows).drop 397).take 329
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 841
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows).drop 214).take 282
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 794
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows).drop 496).take 315
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 827
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows).drop 299).take 310
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 822
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows).drop 97).take 401
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087
end
end

/- ENReplay.Coefficients.Merge09Part0001Slice088 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows).drop 498).take 412
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows).drop 398).take 356
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 868
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows).drop 242).take 358
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 870
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows).drop 88).take 354
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows).drop 0).take 512

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 866
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows).drop 442).take 426
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows).drop 0).take 494

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 920
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092
end

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093


open EN.Certificate.DataOnlyMerge (ReplayTerms)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows

/-- The part of the left input consumed by this stage of the merge. -/
noncomputable def leftDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows).drop 356).take 229
/-- The part of the right input consumed by this stage of the merge. -/
noncomputable def rightDataWindow : ReplayTerms :=
    ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows).drop 494).take 271

theorem dataChecked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 500
    leftDataWindow rightDataWindow = rows := by
  checked_rfl

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093
end
end
