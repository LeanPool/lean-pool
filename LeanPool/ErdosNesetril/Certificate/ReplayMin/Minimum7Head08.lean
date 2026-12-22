/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part06

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Head08 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck64 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [751]) ReplayGraph.Masks7.witnesses64 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [751]
    ReplayGraph.Masks7.witnesses64 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck65 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [758]) ReplayGraph.Masks7.witnesses65 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [758]
    ReplayGraph.Masks7.witnesses65 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck66 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [759]) ReplayGraph.Masks7.witnesses66 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [759]
    ReplayGraph.Masks7.witnesses66 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck67 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [760]) ReplayGraph.Masks7.witnesses67 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [760]
    ReplayGraph.Masks7.witnesses67 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck68 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [761]) ReplayGraph.Masks7.witnesses68 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [761]
    ReplayGraph.Masks7.witnesses68 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck69 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [762]) ReplayGraph.Masks7.witnesses69 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [762]
    ReplayGraph.Masks7.witnesses69 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck70 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [763]) ReplayGraph.Masks7.witnesses70 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [763]
    ReplayGraph.Masks7.witnesses70 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck71 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [766]) ReplayGraph.Masks7.witnesses71 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [766]
    ReplayGraph.Masks7.witnesses71 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head09 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck72 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [767]) ReplayGraph.Masks7.witnesses72 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [767]
    ReplayGraph.Masks7.witnesses72 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck73 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [920]) ReplayGraph.Masks7.witnesses73 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [920]
    ReplayGraph.Masks7.witnesses73 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck74 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [921]) ReplayGraph.Masks7.witnesses74 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [921]
    ReplayGraph.Masks7.witnesses74 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck75 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [922]) ReplayGraph.Masks7.witnesses75 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [922]
    ReplayGraph.Masks7.witnesses75 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck76 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [923]) ReplayGraph.Masks7.witnesses76 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [923]
    ReplayGraph.Masks7.witnesses76 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck77 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [926]) ReplayGraph.Masks7.witnesses77 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [926]
    ReplayGraph.Masks7.witnesses77 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck78 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [927]) ReplayGraph.Masks7.witnesses78 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [927]
    ReplayGraph.Masks7.witnesses78 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck79 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [954]) ReplayGraph.Masks7.witnesses79 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [954]
    ReplayGraph.Masks7.witnesses79 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head10 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck80 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [955]) ReplayGraph.Masks7.witnesses80 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [955]
    ReplayGraph.Masks7.witnesses80 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck81 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [956]) ReplayGraph.Masks7.witnesses81 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [956]
    ReplayGraph.Masks7.witnesses81 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck82 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [957]) ReplayGraph.Masks7.witnesses82 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [957]
    ReplayGraph.Masks7.witnesses82 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck83 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [958]) ReplayGraph.Masks7.witnesses83 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [958]
    ReplayGraph.Masks7.witnesses83 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck84 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [959]) ReplayGraph.Masks7.witnesses84 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [959]
    ReplayGraph.Masks7.witnesses84 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck85 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1022]) ReplayGraph.Masks7.witnesses85 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1022]
    ReplayGraph.Masks7.witnesses85 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck86 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1023]) ReplayGraph.Masks7.witnesses86 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1023]
    ReplayGraph.Masks7.witnesses86 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck87 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1743]) ReplayGraph.Masks7.witnesses87 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1743]
    ReplayGraph.Masks7.witnesses87 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end
