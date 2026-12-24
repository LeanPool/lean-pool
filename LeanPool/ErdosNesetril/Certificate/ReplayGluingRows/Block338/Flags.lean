/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block338.FlagData

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 338. -/

@[expose] public section

/- ENReplay.Batches.PresentBlock338.B0000 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent000 : ∀ i : Fin (indexSliceWidth 137 (0 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (0 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent001 : ∀ i : Fin (indexSliceWidth 137 (1 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (1 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent002 : ∀ i : Fin (indexSliceWidth 137 (2 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (2 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent003 : ∀ i : Fin (indexSliceWidth 137 (3 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (3 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent004 : ∀ i : Fin (indexSliceWidth 137 (4 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (4 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent005 : ∀ i : Fin (indexSliceWidth 137 (5 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (5 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent006 : ∀ i : Fin (indexSliceWidth 137 (6 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (6 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent007 : ∀ i : Fin (indexSliceWidth 137 (7 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (7 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end

section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem FlagPresent008 : ∀ i : Fin (indexSliceWidth 137 (8 : Fin ((137 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (8 : Fin ((137 + 15) / 16)) i))).isSome := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
end
end

/- EN.Certificate.ReplayGluingRows.Block338.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block338



theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  have checked : ∀ i : Fin 137, (decodeFlag root (flagAt i)).isSome := by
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
  intro i
  simpa only [flagAt, Fin.val_cast] using checked (i.cast flagsSize)

end EN.Certificate.ReplayGluingRows.Block338
end
