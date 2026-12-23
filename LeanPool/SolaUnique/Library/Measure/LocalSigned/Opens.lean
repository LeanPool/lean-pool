/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Sets.Opens

/-!
# Local compactness of open subtypes

A local signed datum `Radon.LocalSigned ↥U` on an open set `U` needs `LocallyCompactSpace ↥U`;
Mathlib has no instance for an `Opens`, so this one supplies it from `IsOpen.locallyCompactSpace`.
It lives in its own file because local signed data on height sets `↥I` and on spatial opens `↥Ω`
both use it.
-/

@[expose] public section

namespace PLaplace.Radon

/-- An open subset of a locally compact space is locally compact (helper instance; Mathlib
`IsOpen.locallyCompactSpace`). -/
instance locallyCompactSpace_opens {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (U : TopologicalSpace.Opens X) : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

end PLaplace.Radon

end
