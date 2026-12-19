/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block340.FlagData

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 340. -/

@[expose] public section

/- ENReplay.Batches.PresentBlock340.B0000 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent000 : ∀ i : Fin (indexSliceWidth 158 (0 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (0 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent001 : ∀ i : Fin (indexSliceWidth 158 (1 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (1 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent002 : ∀ i : Fin (indexSliceWidth 158 (2 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (2 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent003 : ∀ i : Fin (indexSliceWidth 158 (3 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (3 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent004 : ∀ i : Fin (indexSliceWidth 158 (4 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (4 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent005 : ∀ i : Fin (indexSliceWidth 158 (5 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (5 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent006 : ∀ i : Fin (indexSliceWidth 158 (6 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (6 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent007 : ∀ i : Fin (indexSliceWidth 158 (7 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (7 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent008 : ∀ i : Fin (indexSliceWidth 158 (8 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (8 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end

section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem FlagPresent009 : ∀ i : Fin (indexSliceWidth 158 (9 : Fin ((158 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (9 : Fin ((158 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
end
end

/- EN.Certificate.ReplayGluingRows.Block340.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block340



theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  have checked : ∀ i : Fin 158, (decodeFlag root (flagAt i)).isSome := by
    apply forallFin_of_slices
    intro part
    fin_cases part
    · exact FlagPresent000
    · exact FlagPresent001
    · exact FlagPresent002
    · exact FlagPresent003
    · exact FlagPresent004
    · exact FlagPresent005
    · exact FlagPresent006
    · exact FlagPresent007
    · exact FlagPresent008
    · exact FlagPresent009
  intro i
  simpa only [flagAt, Fin.val_cast] using checked (i.cast flagsSize)

end EN.Certificate.ReplayGluingRows.Block340
end
