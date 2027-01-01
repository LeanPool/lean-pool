/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part12
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part18

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Head17 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck136 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6011]) ReplayGraph.Masks7.witnesses136 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6011]
    ReplayGraph.Masks7.witnesses136 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck137 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6014]) ReplayGraph.Masks7.witnesses137 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6014]
    ReplayGraph.Masks7.witnesses137 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck138 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6015]) ReplayGraph.Masks7.witnesses138 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6015]
    ReplayGraph.Masks7.witnesses138 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck139 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6142]) ReplayGraph.Masks7.witnesses139 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6142]
    ReplayGraph.Masks7.witnesses139 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck140 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6143]) ReplayGraph.Masks7.witnesses140 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6143]
    ReplayGraph.Masks7.witnesses140 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck141 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6654]) ReplayGraph.Masks7.witnesses141 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6654]
    ReplayGraph.Masks7.witnesses141 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck142 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6655]) ReplayGraph.Masks7.witnesses142 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6655]
    ReplayGraph.Masks7.witnesses142 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck143 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [7071]) ReplayGraph.Masks7.witnesses143 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [7071]
    ReplayGraph.Masks7.witnesses143 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head18 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck144 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [7100]) ReplayGraph.Masks7.witnesses144 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [7100]
    ReplayGraph.Masks7.witnesses144 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck145 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [7101]) ReplayGraph.Masks7.witnesses145 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [7101]
    ReplayGraph.Masks7.witnesses145 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck146 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [7103]) ReplayGraph.Masks7.witnesses146 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [7103]
    ReplayGraph.Masks7.witnesses146 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck147 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [7166]) ReplayGraph.Masks7.witnesses147 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [7166]
    ReplayGraph.Masks7.witnesses147 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck148 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [7167]) ReplayGraph.Masks7.witnesses148 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [7167]
    ReplayGraph.Masks7.witnesses148 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck149 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [8157]) ReplayGraph.Masks7.witnesses149 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [8157]
    ReplayGraph.Masks7.witnesses149 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck150 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [8159]) ReplayGraph.Masks7.witnesses150 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [8159]
    ReplayGraph.Masks7.witnesses150 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck151 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [8191]) ReplayGraph.Masks7.witnesses151 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [8191]
    ReplayGraph.Masks7.witnesses151 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head19 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck152 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [15870]) ReplayGraph.Masks7.witnesses152 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [15870]
    ReplayGraph.Masks7.witnesses152 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck153 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [15871]) ReplayGraph.Masks7.witnesses153 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [15871]
    ReplayGraph.Masks7.witnesses153 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck154 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [16383]) ReplayGraph.Masks7.witnesses154 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [16383]
    ReplayGraph.Masks7.witnesses154 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck155 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [32767]) ReplayGraph.Masks7.witnesses155 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [32767]
    ReplayGraph.Masks7.witnesses155 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end
