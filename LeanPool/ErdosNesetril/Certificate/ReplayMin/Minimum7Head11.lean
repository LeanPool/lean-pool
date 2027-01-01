/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part06
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part12

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Head11 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck88 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1749]) ReplayGraph.Masks7.witnesses88 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1749]
    ReplayGraph.Masks7.witnesses88 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck89 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1751]) ReplayGraph.Masks7.witnesses89 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1751]
    ReplayGraph.Masks7.witnesses89 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck90 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1759]) ReplayGraph.Masks7.witnesses90 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1759]
    ReplayGraph.Masks7.witnesses90 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck91 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1775]) ReplayGraph.Masks7.witnesses91 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1775]
    ReplayGraph.Masks7.witnesses91 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck92 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1780]) ReplayGraph.Masks7.witnesses92 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1780]
    ReplayGraph.Masks7.witnesses92 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck93 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1781]) ReplayGraph.Masks7.witnesses93 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1781]
    ReplayGraph.Masks7.witnesses93 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck94 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1783]) ReplayGraph.Masks7.witnesses94 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1783]
    ReplayGraph.Masks7.witnesses94 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck95 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1788]) ReplayGraph.Masks7.witnesses95 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1788]
    ReplayGraph.Masks7.witnesses95 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head12 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck96 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1789]) ReplayGraph.Masks7.witnesses96 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1789]
    ReplayGraph.Masks7.witnesses96 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck97 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1791]) ReplayGraph.Masks7.witnesses97 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1791]
    ReplayGraph.Masks7.witnesses97 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck98 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1880]) ReplayGraph.Masks7.witnesses98 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1880]
    ReplayGraph.Masks7.witnesses98 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck99 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1881]) ReplayGraph.Masks7.witnesses99 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1881]
    ReplayGraph.Masks7.witnesses99 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck100 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1883]) ReplayGraph.Masks7.witnesses100 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1883]
    ReplayGraph.Masks7.witnesses100 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck101 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1884]) ReplayGraph.Masks7.witnesses101 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1884]
    ReplayGraph.Masks7.witnesses101 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck102 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1885]) ReplayGraph.Masks7.witnesses102 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1885]
    ReplayGraph.Masks7.witnesses102 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck103 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1887]) ReplayGraph.Masks7.witnesses103 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1887]
    ReplayGraph.Masks7.witnesses103 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head13 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck104 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1915]) ReplayGraph.Masks7.witnesses104 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1915]
    ReplayGraph.Masks7.witnesses104 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck105 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1916]) ReplayGraph.Masks7.witnesses105 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1916]
    ReplayGraph.Masks7.witnesses105 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck106 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1917]) ReplayGraph.Masks7.witnesses106 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1917]
    ReplayGraph.Masks7.witnesses106 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck107 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1919]) ReplayGraph.Masks7.witnesses107 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1919]
    ReplayGraph.Masks7.witnesses107 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck108 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [2012]) ReplayGraph.Masks7.witnesses108 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [2012]
    ReplayGraph.Masks7.witnesses108 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck109 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [2013]) ReplayGraph.Masks7.witnesses109 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [2013]
    ReplayGraph.Masks7.witnesses109 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck110 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [2014]) ReplayGraph.Masks7.witnesses110 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [2014]
    ReplayGraph.Masks7.witnesses110 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck111 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [2015]) ReplayGraph.Masks7.witnesses111 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [2015]
    ReplayGraph.Masks7.witnesses111 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end
