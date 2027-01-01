/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part12

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Head14 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck112 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [2046]) ReplayGraph.Masks7.witnesses112 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [2046]
    ReplayGraph.Masks7.witnesses112 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck113 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [2047]) ReplayGraph.Masks7.witnesses113 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [2047]
    ReplayGraph.Masks7.witnesses113 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck114 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [4060]) ReplayGraph.Masks7.witnesses114 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [4060]
    ReplayGraph.Masks7.witnesses114 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck115 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [4061]) ReplayGraph.Masks7.witnesses115 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [4061]
    ReplayGraph.Masks7.witnesses115 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck116 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [4063]) ReplayGraph.Masks7.witnesses116 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [4063]
    ReplayGraph.Masks7.witnesses116 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck117 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [4095]) ReplayGraph.Masks7.witnesses117 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [4095]
    ReplayGraph.Masks7.witnesses117 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck118 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5871]) ReplayGraph.Masks7.witnesses118 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5871]
    ReplayGraph.Masks7.witnesses118 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck119 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5872]) ReplayGraph.Masks7.witnesses119 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5872]
    ReplayGraph.Masks7.witnesses119 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head15 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck120 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5873]) ReplayGraph.Masks7.witnesses120 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5873]
    ReplayGraph.Masks7.witnesses120 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck121 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5875]) ReplayGraph.Masks7.witnesses121 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5875]
    ReplayGraph.Masks7.witnesses121 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck122 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5879]) ReplayGraph.Masks7.witnesses122 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5879]
    ReplayGraph.Masks7.witnesses122 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck123 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5887]) ReplayGraph.Masks7.witnesses123 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5887]
    ReplayGraph.Masks7.witnesses123 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck124 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5905]) ReplayGraph.Masks7.witnesses124 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5905]
    ReplayGraph.Masks7.witnesses124 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck125 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5907]) ReplayGraph.Masks7.witnesses125 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5907]
    ReplayGraph.Masks7.witnesses125 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck126 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5911]) ReplayGraph.Masks7.witnesses126 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5911]
    ReplayGraph.Masks7.witnesses126 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck127 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5919]) ReplayGraph.Masks7.witnesses127 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5919]
    ReplayGraph.Masks7.witnesses127 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head16 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck128 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5941]) ReplayGraph.Masks7.witnesses128 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5941]
    ReplayGraph.Masks7.witnesses128 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck129 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5943]) ReplayGraph.Masks7.witnesses129 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5943]
    ReplayGraph.Masks7.witnesses129 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck130 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5948]) ReplayGraph.Masks7.witnesses130 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5948]
    ReplayGraph.Masks7.witnesses130 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck131 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5949]) ReplayGraph.Masks7.witnesses131 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5949]
    ReplayGraph.Masks7.witnesses131 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck132 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5950]) ReplayGraph.Masks7.witnesses132 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5950]
    ReplayGraph.Masks7.witnesses132 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck133 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [5951]) ReplayGraph.Masks7.witnesses133 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [5951]
    ReplayGraph.Masks7.witnesses133 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck134 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6007]) ReplayGraph.Masks7.witnesses134 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6007]
    ReplayGraph.Masks7.witnesses134 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck135 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [6010]) ReplayGraph.Masks7.witnesses135 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [6010]
    ReplayGraph.Masks7.witnesses135 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end
