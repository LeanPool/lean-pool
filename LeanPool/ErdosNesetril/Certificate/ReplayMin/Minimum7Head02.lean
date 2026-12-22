/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part00

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Head02 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck16 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [102]) ReplayGraph.Masks7.witnesses16 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [102]
    ReplayGraph.Masks7.witnesses16 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck17 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [103]) ReplayGraph.Masks7.witnesses17 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [103]
    ReplayGraph.Masks7.witnesses17 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck18 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [106]) ReplayGraph.Masks7.witnesses18 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [106]
    ReplayGraph.Masks7.witnesses18 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck19 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [107]) ReplayGraph.Masks7.witnesses19 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [107]
    ReplayGraph.Masks7.witnesses19 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck20 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [110]) ReplayGraph.Masks7.witnesses20 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [110]
    ReplayGraph.Masks7.witnesses20 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck21 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [111]) ReplayGraph.Masks7.witnesses21 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [111]
    ReplayGraph.Masks7.witnesses21 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck22 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [120]) ReplayGraph.Masks7.witnesses22 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [120]
    ReplayGraph.Masks7.witnesses22 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck23 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [121]) ReplayGraph.Masks7.witnesses23 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [121]
    ReplayGraph.Masks7.witnesses23 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head03 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck24 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [122]) ReplayGraph.Masks7.witnesses24 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [122]
    ReplayGraph.Masks7.witnesses24 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck25 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [123]) ReplayGraph.Masks7.witnesses25 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [123]
    ReplayGraph.Masks7.witnesses25 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck26 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [126]) ReplayGraph.Masks7.witnesses26 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [126]
    ReplayGraph.Masks7.witnesses26 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck27 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [127]) ReplayGraph.Masks7.witnesses27 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [127]
    ReplayGraph.Masks7.witnesses27 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck28 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [238]) ReplayGraph.Masks7.witnesses28 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [238]
    ReplayGraph.Masks7.witnesses28 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck29 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [239]) ReplayGraph.Masks7.witnesses29 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [239]
    ReplayGraph.Masks7.witnesses29 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck30 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [246]) ReplayGraph.Masks7.witnesses30 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [246]
    ReplayGraph.Masks7.witnesses30 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck31 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [247]) ReplayGraph.Masks7.witnesses31 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [247]
    ReplayGraph.Masks7.witnesses31 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head04 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck32 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [254]) ReplayGraph.Masks7.witnesses32 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [254]
    ReplayGraph.Masks7.witnesses32 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck33 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [255]) ReplayGraph.Masks7.witnesses33 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [255]
    ReplayGraph.Masks7.witnesses33 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck34 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [510]) ReplayGraph.Masks7.witnesses34 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [510]
    ReplayGraph.Masks7.witnesses34 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck35 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [511]) ReplayGraph.Masks7.witnesses35 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [511]
    ReplayGraph.Masks7.witnesses35 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck36 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [615]) ReplayGraph.Masks7.witnesses36 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [615]
    ReplayGraph.Masks7.witnesses36 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck37 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [616]) ReplayGraph.Masks7.witnesses37 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [616]
    ReplayGraph.Masks7.witnesses37 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck38 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [617]) ReplayGraph.Masks7.witnesses38 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [617]
    ReplayGraph.Masks7.witnesses38 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck39 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [619]) ReplayGraph.Masks7.witnesses39 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [619]
    ReplayGraph.Masks7.witnesses39 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end
