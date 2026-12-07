/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.IsoWalk
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Law
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift

/-!
# Bridge to FPP-variance

Transport between the definitions of this library on `ℤ × ℤ` and the FPP-variance library on
`Vertex 1`: the graph isomorphism `gridIso`, the induced equivalences of edges, configurations and
walks, preservation of costs, passage times and i.i.d. laws, the transported estimates of Kesten
and the almost-sure existence of geodesics, and lattice translations as coordinate permutations.
-/

public section
