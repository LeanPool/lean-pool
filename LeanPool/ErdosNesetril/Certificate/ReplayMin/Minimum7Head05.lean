/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part00
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part06

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Head05 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck40 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [623]) ReplayGraph.Masks7.witnesses40 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [623]
    ReplayGraph.Masks7.witnesses40 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck41 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [632]) ReplayGraph.Masks7.witnesses41 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [632]
    ReplayGraph.Masks7.witnesses41 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck42 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [633]) ReplayGraph.Masks7.witnesses42 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [633]
    ReplayGraph.Masks7.witnesses42 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck43 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [635]) ReplayGraph.Masks7.witnesses43 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [635]
    ReplayGraph.Masks7.witnesses43 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck44 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [639]) ReplayGraph.Masks7.witnesses44 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [639]
    ReplayGraph.Masks7.witnesses44 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck45 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [655]) ReplayGraph.Masks7.witnesses45 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [655]
    ReplayGraph.Masks7.witnesses45 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck46 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [656]) ReplayGraph.Masks7.witnesses46 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [656]
    ReplayGraph.Masks7.witnesses46 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck47 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [657]) ReplayGraph.Masks7.witnesses47 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [657]
    ReplayGraph.Masks7.witnesses47 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head06 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck48 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [659]) ReplayGraph.Masks7.witnesses48 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [659]
    ReplayGraph.Masks7.witnesses48 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck49 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [662]) ReplayGraph.Masks7.witnesses49 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [662]
    ReplayGraph.Masks7.witnesses49 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck50 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [663]) ReplayGraph.Masks7.witnesses50 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [663]
    ReplayGraph.Masks7.witnesses50 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck51 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [671]) ReplayGraph.Masks7.witnesses51 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [671]
    ReplayGraph.Masks7.witnesses51 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck52 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [684]) ReplayGraph.Masks7.witnesses52 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [684]
    ReplayGraph.Masks7.witnesses52 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck53 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [685]) ReplayGraph.Masks7.witnesses53 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [685]
    ReplayGraph.Masks7.witnesses53 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck54 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [687]) ReplayGraph.Masks7.witnesses54 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [687]
    ReplayGraph.Masks7.witnesses54 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck55 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [691]) ReplayGraph.Masks7.witnesses55 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [691]
    ReplayGraph.Masks7.witnesses55 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head07 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck56 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [692]) ReplayGraph.Masks7.witnesses56 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [692]
    ReplayGraph.Masks7.witnesses56 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck57 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [693]) ReplayGraph.Masks7.witnesses57 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [693]
    ReplayGraph.Masks7.witnesses57 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck58 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [694]) ReplayGraph.Masks7.witnesses58 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [694]
    ReplayGraph.Masks7.witnesses58 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck59 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [695]) ReplayGraph.Masks7.witnesses59 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [695]
    ReplayGraph.Masks7.witnesses59 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck60 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [700]) ReplayGraph.Masks7.witnesses60 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [700]
    ReplayGraph.Masks7.witnesses60 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck61 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [701]) ReplayGraph.Masks7.witnesses61 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [701]
    ReplayGraph.Masks7.witnesses61 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck62 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [703]) ReplayGraph.Masks7.witnesses62 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [703]
    ReplayGraph.Masks7.witnesses62 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck63 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [750]) ReplayGraph.Masks7.witnesses63 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [750]
    ReplayGraph.Masks7.witnesses63 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end
