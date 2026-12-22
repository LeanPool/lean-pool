/-
Copyright (c) 2026 Haruhisa Enomoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haruhisa Enomoto
-/
module

public import LeanPool.ExtriangulatedRealization.Realization.Extensions
public import LeanPool.ExtriangulatedRealization.Realization.TriangleProofs

/-!
# Realizations go to distinguished triangles (Proposition 2.3, Step 3)

The realization arguments share the connecting-map construction in `ExtensionMaps`.
`TriangleProofs` imports the connecting-map formula from `Extensions`, so Lake finishes
compiling `Extensions` before starting `TriangleProofs`.
-/
